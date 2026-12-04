import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part063
noncomputable def c158M : Machine 4 := unpackMachine4 20783589207
noncomputable def c158tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc00f033c03f00cc000000c0c303cc0
noncomputable def c158tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f31c0c4331ccc7f31
noncomputable def c158tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c158tlll c158tllr
noncomputable def c158tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337f0d0c3730d3c340cd
noncomputable def c158tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0323f37fcd00c8c32
noncomputable def c158tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c158tlrl c158tlrr
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c158tll c158tlr
noncomputable def c158trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00fb03e30f8ff2fcc8cf2f3cbff2
noncomputable def c158trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03f00c003ccf8f3efcfb003
noncomputable def c158trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c158trll c158trlr
noncomputable def c158trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3f30c3c3cf0f0c33c0ff03030ccc3
noncomputable def c158trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c158trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c158trrl c158trrr
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tlll_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlll.values = true := by
  decide +kernel
theorem c158tllr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tllr.values = true := by
  decide +kernel
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c158tlll c158tllr (by decide +kernel) c158tlll_closed c158tllr_closed
theorem c158tlrl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlrl.values = true := by
  decide +kernel
theorem c158tlrr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlrr.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c158tlrl c158tlrr (by decide +kernel) c158tlrl_closed c158tlrr_closed
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trll_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trll.values = true := by
  decide +kernel
theorem c158trlr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trlr.values = true := by
  decide +kernel
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c158trll c158trlr (by decide +kernel) c158trll_closed c158trlr_closed
theorem c158trrl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trrl.values = true := by
  decide +kernel
theorem c158trrr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trrr.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c158trrl c158trrr (by decide +kernel) c158trrl_closed c158trrr_closed
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 431589227
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0f033c030300c00003000cc030c0
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cd3334f3100c4c310cc40f1
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3230cbc320ccbf32
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff030cf8f3ef00ccc3
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 431589247
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x334c0cd303c40cf1333c7330c000c7300c00000300c0cc30c031
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30cfcc30ccfb333e3c00c3332ccccb303233334303200ccb303e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 431589287
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f100340cd3030f0c0000c003c00031
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f303fc0f0c33cfb0030cc8f3230fbc03
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 431589327
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0330f83323cc8f3e033403103c4c0c000000c3c30c32
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 431589347
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cc3e0cc8f323cf803200340cd00c40003030f0c03c4c32
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 431589367
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c40cd00c8f0c000000c3030031
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00cf03fc0cf3e3cc803e30f8c03
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 431589427
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd303403130f0f3c03c7f00f303c000000c003c0003c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30fc033cf8c033c0cf3200f8c3203340320cc8c3e
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 431589447
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c400cdfc0c4f0f1fc3c4f33cfccf3f03c00000f03c0ccf00031
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c3fc30cf33efccfbf00300ccbf03efc3343032fc0c8333e
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 431589467
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3230c83cd3f37c32033403103c433c0000c3c3cf0ccd
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0ccc3f00ff03f30cc3e0cf8ff233cbcf2ffc8f3e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 431589487
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc33cf8f3230fbc0330c80f10334f3c0000c3c00c4332
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 431589527
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433103c40cd3cf00fc00003c030f0031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33fc8c3e0cc8f3233c8f3e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 431589547
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc33cf8f3230fbc0330c80f10334f3c0000c3c00c4332
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 495589207
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323c340cd00c800d000003103c4c0d
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00cf03fc0cf3e3cc803e30f8c03
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 559589207
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00cc320cc80f100000310334f32
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1903589207
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc310f033c000c40c00003000cc030c0
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcd30c8ccd3cc40f103343cd
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3e0cfbcf23ccbf3233c8ff2
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cc0f0c3cfc3fc0ccc3f30ffc3
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 14703589207
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd00c8c0d03c400d3c37f00f303c000000c003c00031
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcc33c0ff0300fcf3e300c03e0cc8f3230fbc03
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 751589227
noncomputable def c175tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc0fc000c0c3003000003000f003300
noncomputable def c175tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccf03fc00033c0c
noncomputable def c175tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c175tlll c175tllr
noncomputable def c175tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c73ccc333ccc0f33fcc
noncomputable def c175tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf1f3c40f1ccc4f31fcc70f1
noncomputable def c175tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c175tlrl c175tlrr
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c175tll c175tlr
noncomputable def c175trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd3c37f0d0334ccd
noncomputable def c175trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cb33230cbc320cc8f32
noncomputable def c175trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c175trll c175trlr
noncomputable def c175trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf833eccf8c3effc803ec0fbc3e
noncomputable def c175trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c175trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c175trrl c175trrr
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tlll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlll.values = true := by
  decide +kernel
theorem c175tllr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tllr.values = true := by
  decide +kernel
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c175tlll c175tllr (by decide +kernel) c175tlll_closed c175tllr_closed
theorem c175tlrl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlrl.values = true := by
  decide +kernel
theorem c175tlrr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlrr.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c175tlrl c175tlrr (by decide +kernel) c175tlrl_closed c175tlrr_closed
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trll.values = true := by
  decide +kernel
theorem c175trlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trlr.values = true := by
  decide +kernel
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c175trll c175trlr (by decide +kernel) c175trll_closed c175trlr_closed
theorem c175trrl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trrl.values = true := by
  decide +kernel
theorem c175trrr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trrr.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c175trrl c175trrr (by decide +kernel) c175trrl_closed c175trrr_closed
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 751589247
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1f33c40031f00c7c0f1fc030f30c00003f0003c033f30c
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccbfccd0c0cb30320f3373ccdfc03400cdf0334fccd
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfbc33e0ccfb333e3c0fbf03efccc8303ecc0f8033e
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3cc3ccf0f33c0cff0330c3cff0f3
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 751589267
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3340cf13c037f00d000c4f0f100003f000fc033f0f1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f30ccf8f033fc0ccf03e0c0c803320c0fbf03e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 751589287
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f0c3033c0cfc33f003303c000000c003c03cc0
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334f0d0c3730dfc3700d3037cf1c3c4cf10037c0d
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f803e3ccbf32c0fbc320ccb032f33403230cb332
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ccff33c3ccc33f0cff3eccf8f3ec0cf333
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 751589327
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3c340f1fc30031303400c3033f000003c00f303c0c
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33f3cfc333cf8c333ccc03e30f83320334c323ccbc3e
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 751589347
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d03c4c0df037c0cfc33f000003c00f300031
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf330cfc333cccc3ef0f8f3230c833200f8f3e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 751589367
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d03c4c0df037c0cfc33f000003c00f300031
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf330cfc333cccc3ef0f8f3230c833200f8f3e
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 751589427
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d03c4c0df037c3cfcf3f000003c00f300031
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf330cfc333cccc3ef0f8f3230c833200f8f3e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 751589447
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cff33e3c3cc333efc0c803323ccfbf0cd00334f0cdfc0c40000fc0f00031033c43032
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 751589467
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3fccf8f0f30ccfbf03200cc8f33efc33400cd3c334003100003f03c033c43032
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 751589487
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d03c4c0df037c3cfcf3f000003c00f300031
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf330cfc333cccc3ef0f8f3230c833200f8f3e
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 751589527
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcff03c3cfcf3cc00003c00fc003c0
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340f130340310ff0ffcfff0331
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3cc8cf23fc8c32fc340cd0f34332
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc33f0f8f3e30ccf33
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 751589547
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccd3c34c0df037f0d00c7c3cfcf3f000003c00f3000f1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff333cfbc3e0cf803e0cc8f3230fbf3e
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 815589207
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303200334f0cdfc3340cf1000000031fc0c7f00d
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3fccfbf0333c3cc333e00cc8f03efc0f8f33e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 879589207
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cff0333c3ccf33efc0f8333efccfbf032fc3343032003340000000c40cf13c3340332
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 2223589207
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd033c400cd3c334f03100003c000000c7f031
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf0f3fc3ccf33efc0c803320ccfbf33e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 15023589207
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334c32f034f0dfc3403103c7f000003c00f300c0d
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f3ccff33f3ccf3e30ccc3e3cc803ef0fbc33
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1071589227
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333ccccc300ccc33000cc0300c000003000f0030c
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c733103c70f100c7031cf30fccff30331
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff2ccc8f32fccb3cd30cbccdc334ccd0f34332
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf33cfbf3ef0f833eccfbc33
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1071589247
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc340310000ccc3f300f1
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccc3e30c83323cc8f3e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1071589327
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3cc8c3ef0ccc3203c40cd3f300000c30ccc00c4332
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1071589347
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc830d03340310000ccc3f300f1
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e0cc8f3230fbc33
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1071589367
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c40cd30c8fcc0000ccc0f30031
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3330f833e3cfbf33
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1071589427
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303403103c4ffc33f3cfcfff3f3cf0f0f3cf300000f003f0030f00fc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff3330cfc3e3cfbc3300f83323cc80cd3c37f0d30c8c3e
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 1071589447
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337c0dfc340310000cfc3ff00f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccc3e30c83323cc8f3e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1071589527
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433103c40cd0ff0ffc00003c033f0031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33fc8c3e0cc8f3233c8f3e
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 1071589547
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3cc8c3ef0ccc3203343cd00c400033f0ffc03c4332
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1135589207
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f34fcd30c80cd000003103c4ccd
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3330f833e3cfbf33
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1333989287
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c43c0000030003000cc
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e003ccf230c83323cc8ff2
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 14133989287
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c40f10034cc00000c003c000cc
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e00fcf3200c8c320cc8c3e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1333989487
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd0334ccd3cc4c310cc40f103f30c0cf0330000030000300031
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0cfbff230f8f3ef3cbf3233c833230cbc323cc8ff2
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 14133989487
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0d00c433103c7cc0ff03f000003c0003000fc
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc03e30f8f3e3cc8cf20f34c320cc8ff2
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1343589427
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0cf003103c4cc00000c003c0003c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e3cf8332033403230c8f32
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 14143589247
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccd033c4ccf1003340031300c4330c00003300cccc30c0f1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff333fc333ecccf8c0ff0cccb33320c0cb303200ccb303e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14143589447
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cdfc3340cf13c3c7f0f100337f33c000c4333c00003f03c3ccf3f031
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fffcfffc3fc0cff0f3fcf33efccfbf03efc0c803320ccf8f0ff
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 2693997207
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30f30cbc3230380f10334031000300030c4ccd
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 5253997207
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0c0c0c33038c32f0c800303340f10034031000300030c4ccd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 7813997207
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c033c00c0c033300cc0000000c00003000c300
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c40cf1003343331000c430310f0c43f31
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53184) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f23f0c8f3323fcc8f0320cf343fcd0c0c83c32
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0fc38030300c3c3c0e3cfc8fff20c038330e
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53184) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 9093997207
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333400cd0c33400f10ccc43f31033c4303133f00003133300000030000c0c030f000c31
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00c0c030f0cc38fff20c0383f0e3f3c83f323c3c8f0320ff3430320ccc8f3f2
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 10373997207
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc030300ccc030f00c30000000c00033000cf00
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd033c400cd0c3343f310c0c43c310ccc400f1
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f23f0c8f3323fcc80c320ff3430323c0c83c32
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0fc38030300c3c3c0e3cfc8fff20c038330e
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 15493997207
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c4cf1f3c4c31000300000c7c31
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c0c33f3cfcc0ef334c32f0cbc0e
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 18053997207
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1c0340cdc0c4c31000300000c40f1
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcf03330c33f300c30330cbc32303b303
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 21893997207
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd0c33400f10ccc43f31033c4cfc0000c4c0c000000c00030f003031
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0cc383f0e00c0cf3f23ffc8f0320ff3430323c3c8300e
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 137197207
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf0330c8c0e0c0f0f10337031000003103c70cd
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 143597207
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0f00330c8c0e0c0f0f10337031000003103c70cd
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 149997487
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303303b0cd30c8c03c3c703103c703c000003c00c40cd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1445997207
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3230f830303c4c0d0003c0000c40cd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 2725997207
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3230f830303c4c0d0003c0000c40cd
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 4005997207
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c03230c8c3e03c4c0d0003c0000c40cd
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 5285997207
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003cc3230f800303c4c0d0003c0000c40cd
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 7845997207
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3230f830303c4c0d0003c0000c40cd
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 9125997207
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3230f830303c4c0d0003c0000c40cd
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 10405997207
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c03230c8c3e03c4c0d0003c0000c40cd
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 11685997207
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003cc3230f800303c4c0d0003c0000c40cd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 14245997207
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30300fcc3e0334c32000c0f10037c000000c0000c4c0d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 15525997207
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccdf3c4c0df037c3103c40310003c0030c4cf1
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff0f830330cbc3230f803f
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 16805997207
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3230f830303c4c0d0003c0000c40cd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 18085997207
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f130370310003c0000c40f1
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcf0300fc30330c8c3e300f303
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 21925997207
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3230f830303c4c0d0003c0000c40cd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 24485997207
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc00330c8c3e0c0c00d30340310003c0003c40cd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 7852397207
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0320f0c83fcd0f33433cd0c0c80cf1003340031000000c00003c430cd
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c3f3e0f0f8333e00c0cf3f23ffc8f0f23ccc8ff323f3c8303e
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 175597207
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc3ef00f303c3370f10337031000003103c4c32
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 197997227
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc7031000300c00c43f1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0ccce30c80f2c3cbcce
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 197997247
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc7031000300c00c43f1
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0ccce30c80f2c3cbcce
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 197997367
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c80f233383f1000300c00c40cd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 197997467
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc7031000303c00c43f1
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0ccce30c80f2c3cbcce
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 197997567
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccce3f383f203c8cf23fc83cd0fc40cdcff0000c0f30fc00c4c32
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 197997587
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd30c8ff1ffc40cdc0c43f1000303c00c73f1
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338303c3cb00e333b303
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 201197207
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd3fc7ff1c037cf10fc7031000003133c73f1
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0cccef33b0f230c80f2f038c03
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1487597207
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff103343f10000031c0c73f1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcc0cf03fc0fcce03cb0f23338303
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 7887597207
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1303c7c0f10c3c40031000003000cc00000f1
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c800cd000c8c00dfc3c403f100037c00d
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338f00efc038300ef00c83032003cb300e
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003ff00300c0f30033000fc0030c00cf003
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 14287597207
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c70310000c0000c40f1
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc33400dcfc4ff1ffc700d
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c245tll c245tlr
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcf03fc0c303300fc03cc0c003333bcce3038c3203cb0f2f03b003
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 20687597207
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1f33c43cf1c33c7c0f1033c4ccf1c03c70031003c730c00000030c0000c4c0f1
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x332c00c83032c0337c30d003340032c0c37c3f100c3703f1ff3c403f130fc4c30d
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc003cc3380003fcc3b330e3cc3830cecc03b000e0c03800f230ccbc332c03c8330e
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf030cc03ff0c0f030330c0cc0c3ff00f3c033f00fcc03c300ccc030f00c0303
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 213997487
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd00fc4000d3c3c400f10c3c7f0f100cf0f03cfc0f0003c0000030000c0f00031
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c3fc00c03030c00c30ce0000cf0033c038c00e0c0383032300cbc032003cbf00e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 229997247
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc70310003c0c00c43f1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0ccfe30c80f2c3cbcfe
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 229997327
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0c0c0cd30c80f2f030031000000c30303f1
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 229997527
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cff233f8ffe03c8cf203343cd30c83f2
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 229997567
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c80f233f83f10003c3c00c40cd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 14319597207
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340cd0fc400d30340f133c7c000000c0000c7cf1
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff00c30300ffc3e33f80f2c0c8c3230f8003
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1538797207
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c0c0c3033400000c4c32
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 2818797207
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c0c0c3033400000c4c32
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 4133997207
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f30c8c3e0c0cc0d03340310003c0003c4032
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 10501997207
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc8c3233340f10334fcd30c73c000c73000003000c300f31
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c0c30f0c30f3c3bff2303bf320cc8f32f3c8303
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 10533997207
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f30c8c3e0c0cc0d03340310003c0003c4032
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 14338797207
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0030c0c0c300340cd0000c0000c4c32
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 15621997207
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c7cf10334c31000300000c7c31
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fc33f3cfc30330cbc32f0380c3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 15653997207
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3337cf13037c0d30c7c310003c0000c4cf1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0c0c0c330cbc32f0f803f
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 16898797207
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0c0c0c3033400000c4c32
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 22021997207
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33433cd033c43f31003c400cd0c0c4cfc0000c4c0c000000c00030f003331
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc00c30fc380303000fcfff20c038f0f20c0c8f0323cfc8330e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 22053997207
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc3230f830303c4c0d0003c0000c40cd
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1797997207
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd3cc4c310cc40f1cf030c00f0330000030000300031
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c30f3038ff2ffc8f0e33c8f32fcc8c323f34032f0cbcf2
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 5637997207
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd00c80cd3cc40f133373c000c73000003000c300c31
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c30f3c38303030fcf2ffc8f32f0c8332fcc8c0e
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 8197997207
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3fff23038f0e3ccbf3200c8c32f0cbcf2
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 9477997207
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3fff23038f0e3ccbf3200c8c32f0cbcf2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 10757997207
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3fff23038f0e3ccbf3200c8c32f0cbcf2
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 12037997207
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3cc40f103373c000c73000003000c300c31
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3cc0e3c38003fccbcf230cbc323ccbff2
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 14597997207
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30d0334f3100c4c3103c4cc0cf033000003000c300fc0
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcf0effc8c0e000cf32fcc8c323f34032f0cbcf2
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 17157997207
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f340cd3cc40f133373c000c73000003000c300c31
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33fffc8c0e3c38cf2f3c8f3230cbc32fcc8ff2
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 18437997207
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccd0f340f10cc4f3103340310f033c00300000c003300c300c31
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330cfc33c38c0e0c383033fc8cf2f3c8f3230cbc32fccbff2
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 20997997207
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd03c43313cc40cd00c70c0cf0330000030000300c31
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcc0e3fcbff23c3bf3233cbc3200c8c323ccbcf2
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 22277997207
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030cffff23038f0e3ccbf3200c8c32f0cbcf2
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 24837997207
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3cc40f103373c000c73000003000c300c31
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c33f3038f0e0c0ff32f3c833230cbc323ccbff2
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 521197207
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf130cc40f3133cc4cc31000000031300c40331
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3233f343032cc0c8c3cd30334cccd00f340fcd
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f20f3cb3cf20cfc830f2cf0cb3332cfccb30f2
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c330303c0c3c0ecffc8300e030380303
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 527597207
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f0033038f0e0c0c03230c80f100000310334f32
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1829997207
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c7f000003c000c03cc0
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e0c0cf32033403230c8c3e
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 3109997207
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3433103c4c0df303fc00003c00fc00031
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3e3cf83033cc8cf20f3403230c8ff2
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 4389997207
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13037cc00003c00fc00031
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e0c0cf3200c8c320cc8c3e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 5669997207
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13037cc00003c00fc00031
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0cc3e00c8c323cc8f3e
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 8229997207
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e0c0cf3200c8c3230f8f0d03c4c0df300000f003f0000c40cd
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 9509997207
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e0c0cf3200c8c3230f8f0d03c4c0df300000f003f0000c40cd
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 10789997207
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e0c0cf3200c8c3230f8f0d03c4c0df300000f003f0000c40cd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 12069997207
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13037cc00003c00fc00031
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0cc3e00c8c323cc8f3e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 14629997207
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303403103c400d3c03f000000c00f003cc0
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf80030c0cf32033403230c8c3e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 17189997207
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3e0c0cf3200c8c3230f8f0d03c4c0df300000f003f0000c40cd
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 18469997207
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403103c400d3c03f000000c00f003cc0
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0300fc003300c30300f8c3e00c8c323cc8f3e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 21029997207
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c340310cc40f10303cc00003c00fc03fc0
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e3cf83033cc8cf20f3403230c8ff2
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 22309997207
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3e0c0cf3200c8c3230f8f0d03c4c0df300000f003f0000c40cd
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 24869997207
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c4c0d3c37cc00003c00fc00031
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030cc3e30c83323cc8f3e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 8236397207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcd00c80cd000003103c4ccd
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e0c0fff23ccbf32f3c8c3e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 21036397207
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c8ccd0f34fcd0cc40f100000c000c40cd
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf8303f3c8ff23ccbf3233cbff2
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 559597207
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30fc0330f8f3e0c0c03230c80f100000310334f32
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 3333997207
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3337cf1c3c4cf10334c31f0c40310003000c0c40f1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ffccc30fcc3c333ccccc0e30cbc32f038f33
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 5893997207
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf334c32c334c0d0334ccd33c4c31f0c40310003000c0c7cf1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c00fc03f30f03ccf33fccc333f038033cccf0f3
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 9733997207
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031030c40031f0f03cfc00c0c7cf00f0303cc0000003c000f0c03ccc0
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf334fccd0c334f0cd033343cf103034ff313f0c4f3310c3c400cd
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff32ffccbf3320ccc8f3320fcc83c323f0c8f0323ff343032fc0cbfc32
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f000cc033300c3cfc0e3cc3bfff2ff3cbf3f23c038ff0e
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part063
