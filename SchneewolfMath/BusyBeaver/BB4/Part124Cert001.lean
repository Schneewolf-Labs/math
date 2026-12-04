import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def c165M : Machine 4 := unpackMachine4 14589489217
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330400cd0ffc003010030430f00f3c00330000c0303003cc033f0
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc00c30330c003f000f8033e03f3400c2033080f3e
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 14589497217
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c0c300c040cd
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 14589505217
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200f80c303040cd00c0c300c04302
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 14589513217
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00308003e00c0c00c1003340c01000c0303000c040302
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 14589537217
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3073013c07f01c007c0100c0c300004301
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c300fc03e000c0c3c0080c203f70fd000b0c2
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 14589553217
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f030c0c200f803f33f40c103f7c3000c0c300c07cfd
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 15869441217
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c0001c004301
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30c03ec0080c2c308003
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 18429489217
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f8c03030c00d00c030103040c2
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 510593237
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc303c803ec0f80c13304c0c00c30300c0430d
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 510625237
noncomputable def c174tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c174tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0ffc03f0c3c0cf0f3c33f0
noncomputable def c174tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 240) c174tlll c174tllr
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33040c1c3073013f303013c043ccc330ccc3c30c0c0c3330c03333cc
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c174tll c174tlr
noncomputable def c174trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370cd333730dcf04fc10c340cd
noncomputable def c174trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb3323cc8c323f34032c0c8332
noncomputable def c174trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c174trll c174trlr
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0c3cff80c3330f0feccf80fec0f83f2cfc803e0cf83fe
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c174t⟩
theorem c174tlll_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tlll.values = true := by
  decide +kernel
theorem c174tllr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tllr.values = true := by
  decide +kernel
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 240) c174tlll c174tllr (by decide +kernel) c174tlll_closed c174tllr_closed
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trll_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trll.values = true := by
  decide +kernel
theorem c174trlr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trlr.values = true := by
  decide +kernel
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c174trll c174trlr (by decide +kernel) c174trll_closed c174trlr_closed
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 510633237
noncomputable def c175tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c175tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccfc0ff00030c0c
noncomputable def c175tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c175tlll c175tllr
noncomputable def c175tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc330ccc0f30fcc
noncomputable def c175tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cc04f010304cc1
noncomputable def c175tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c175tlrl c175tlrr
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c175tll c175tlr
noncomputable def c175trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf340cdc03430dcc370cd
noncomputable def c175trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3f200fb0f20ccb33203c83f2
noncomputable def c175trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c175trll c175trlr
noncomputable def c175trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3feccf80fec3fb3fe
noncomputable def c175trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3cc0cf03030ccc3
noncomputable def c175trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c175trrl c175trrr
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tlll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlll.values = true := by
  decide +kernel
theorem c175tllr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tllr.values = true := by
  decide +kernel
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c175tlll c175tllr (by decide +kernel) c175tlll_closed c175tllr_closed
theorem c175tlrl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlrl.values = true := by
  decide +kernel
theorem c175tlrr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlrr.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c175tlrl c175tlrr (by decide +kernel) c175tlrl_closed c175tlrr_closed
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trll.values = true := by
  decide +kernel
theorem c175trlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trlr.values = true := by
  decide +kernel
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c175trll c175trlr (by decide +kernel) c175trll_closed c175trlr_closed
theorem c175trrl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trrl.values = true := by
  decide +kernel
theorem c175trrr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trrr.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c175trrl c175trrr (by decide +kernel) c175trrl_closed c175trrr_closed
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 510665237
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0304cc1f307c0c00c30303030301
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c0f80c3330fcf2fcf40f233c803e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 510673237
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc303c803ec0f80c13304c0c00c30300c0433d
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 510705237
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c10ff0400c10fc3003010c304cff00c030c0f0000c0c03030fc0330c
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c3fc333ff800c30c30cc03e303f80cf203cf400f2000f8c3fe
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 510713237
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304fcc0c0730133303cc3c300ccc3333cc
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c179tll c179tlr
noncomputable def c179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec3c83f2cfc833dccf73c133043c13f040f2
noncomputable def c179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trl.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trr.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 510625257
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30ccc3fc3ff03033f3033c3c3000c0c303cc3cf0
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d03373c1c03430d3c040c1c004301cc070c1
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f20ccb3323cc8032c0cb3cd33343cd3f34c32
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0c0c3c30ccc3ccf80fecfc803e0cf83fe
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 510633257
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c004f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33400dc03730d03070c10c073013c073c1
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0cfb0f20fcb3f20ccb332cf34032c0c80f2
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0cf03030f0c3300c3030ff8003c00f303
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 510705257
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30703dfc073013c040c1c004cccf330c0c00c0c30f030301
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30fff2cfc8ff200f8cf2f3c80f2c3f4032c3c83f2
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 510713257
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3f43fdcff4332
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30cf80fe0ffb0c3
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 510625277
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333430dcc340cd3c040c13f30301cc070c1
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcb3323cc80f2c0c8c32cf34fcd00c8332
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3c30ccc3ccfb0fe00fb03e0cfb3fe
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 510633277
noncomputable def c185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc004c013330fcc0004ff03030f3000c0c3033c0f0c
noncomputable def c185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3430dcc340cdc30400dcc04f01030700d
noncomputable def c185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c185tll c185tlr
noncomputable def c185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33ecfc803ec0f80f2c3c833200cb032ccc83f2
noncomputable def c185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0cf03030f0c3300c303cff8003c00f303
noncomputable def c185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c185trl c185trr
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tll_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tll.values = true := by
  decide +kernel
theorem c185tlr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tlr.values = true := by
  decide +kernel
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c185tll c185tlr (by decide +kernel) c185tll_closed c185tlr_closed
theorem c185trl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185trl.values = true := by
  decide +kernel
theorem c185trr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185trr.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c185trl c185trr (by decide +kernel) c185trl_closed c185trr_closed
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 510705277
noncomputable def c186tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xeebab0000395c5ae5d0012cd5403e5d0012cd54013ab0000395c0009d00000d2400000000001802774700000180d7747000001809775d00000d24
noncomputable def c186tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x5ae5d02597d6403d6b65f2c95c001eb65f2c95c0009d02597d645ad6b65f2c95c7ad6b4b2ac95c03d6b4b2ac95c0000f4b2ac95c7ad6b65f2c95c
noncomputable def c186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1598051217754460) c186tlll c186tllr
noncomputable def c186tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x5ad724b2acbf50009d0012cbad9775d0012cbad000044b2acbf5013ba00003b9d000000000320100000001302010000065f30201eebba00003b9d
noncomputable def c186tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x40000048e013ba00000382eebba0000038203d7265f2cbf503d724b2acbf55ad7265f2cbf57ad7265f2cbf5001f265f2cbf5
noncomputable def c186tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2161031235947509) c186tlrl c186tlrr
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2162039331585380) c186tll c186tlr
noncomputable def c186trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7ad724b2f9eb27ad7202595eb2001f202595eb25ad724b2f9eb27cbba00009eb2d75720000048e00000655977925cbba00009eb25ad7202595eb2
noncomputable def c186trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3d6bbe5975ca001eb655975ca5ad6bbe5975ca7ad6bbe5975ca7ad6b655975ca0000400009ec2000044b2f9ec25ad6b655975ca03d6b655975ca
noncomputable def c186trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 67561096978098) c186trll c186trlr
noncomputable def c186trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x98130000402597cf65cbba02597cf67cbba02597cf60009d000775ea0000fbe5975ca013ba0012cade5cbba0012cade9775d000775ea
noncomputable def c186trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3e5d4b2f966b5ae5d4b2f966b7ae5d4b2f966b5ae5d0259566b013ab0000964beebab0000964b0009d0259566b7ae5d0259566b
noncomputable def c186trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1261410323) c186trrl c186trrr
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2112022476234) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 692082440144014) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x4b2f9025970259565f2c4b2ac0012c000090000300000), (unpackWindows 22 4 5 0x9775d03e5d7ae5d5ae5d0009deebba7cbba5cbba013ba001f203d727ad725ad720000feebab013ab001eb03d6b7ad6b5ad6b0000400000), c186t⟩
theorem c186tlll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlll.values = true := by
  decide +kernel
theorem c186tllr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllr.values = true := by
  decide +kernel
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1598051217754460) c186tlll c186tllr (by decide +kernel) c186tlll_closed c186tllr_closed
theorem c186tlrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrl.values = true := by
  decide +kernel
theorem c186tlrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrr.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2161031235947509) c186tlrl c186tlrr (by decide +kernel) c186tlrl_closed c186tlrr_closed
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2162039331585380) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trll.values = true := by
  decide +kernel
theorem c186trlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlr.values = true := by
  decide +kernel
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 67561096978098) c186trll c186trlr (by decide +kernel) c186trll_closed c186trlr_closed
theorem c186trrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrl.values = true := by
  decide +kernel
theorem c186trrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrr.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1261410323) c186trrl c186trrr (by decide +kernel) c186trrl_closed c186trrr_closed
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2112022476234) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 3) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 692082440144014) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 510713277
noncomputable def c187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f70c1cc04f01030433d
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c187tll c187tlr
noncomputable def c187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ecfc803ec0fb0f2c0cb33203c83f2
noncomputable def c187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3c3fb3fe030ccc3
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tll.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlr.values = true := by
  decide +kernel
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trl.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trr.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 510569297
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304c010c07301303000100c0c300033001
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30c03e000f003c0c80f203370cd00cb0f2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 510577297
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c10004c0100c0c303030301
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c03ec00c0c3c0c80f203370cd00cb0f2
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 510585297
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c0c303030301
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030f0f2c33703203c803e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 510609297
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc10cc073301cc007330c0c0040301cc03333300c0300330000c330300ccc0330c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccc33030c0cc33000c003e00cf800c3033c800f2303c8cccd303340ccd300c8ccf2
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 510617297
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c0c303030301
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030f0f2c33703203c803e
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 510633297
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2554000e1540020e0c8550000f830804000012c2010000c83080404a8006549012af7bdf0004ac18f7c0012ac7bdf0004a800092400000000602aaa8000180012a3831f000000003201
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf7c184c04a807062b0001064184c95900003030000002584c00031f06130008c7c2ac80020009ab200090642ac8002000048e0008c7be1540023def85525540002a680023df0ab2
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 605616213) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7c18f8419000e0f7bd8f7c18f1c1800240018000), (unpackWindows 4 3 5 0x12a4aa80020000), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 605616213) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 510649297
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c0c303030301
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030f0f2c3f703203c803e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 510657297
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f013007c0100c0c303030301
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c03ec00c0c3c0c80f230f40fdc3f70f2
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 510561337
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0f200f830100c000c30300c1
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 510673357
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303c803e300c0c100c0c0c0c0403d
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 510561377
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc303c803e0c0403030300c1
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1790561397
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030c0c100c0c0c0c040f2
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 8190561397
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030c0c100c0c0c0c040f2
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 20990561397
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f303010304f0c00c00f03030ccc
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f030c3c300fc0fe0fc803e0cf83fe
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 22270561397
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030c0c100c0c0c0c040f2
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 23550561397
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030c0c100c0c0c0c040f2
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 24830561397
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030c0c100c0c0c0c040f2
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 510625437
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc04303c0ccf03f3c3f3c0f3f0000c0f0303c3c0fff0
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c033e03cf800c3003c80cf20c33433cd0ff34003e
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 510569477
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc04c3c00c3c30c0f0301
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c3c803e030fc323337ccd30c80f2
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 510577477
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30400d3c07f0103040010c07c3000c0c3030f3301
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30c0f2c3c803ef33403203370cd3337c32
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 510585477
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc34f0d03070c10c373013c04c3c00c3c300c07f01
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f03e030f0c303cb0f23337ccdf0c803e
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 510609477
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04f3cfcf3c3c00c3c3030f033c
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcf200f80f23337ccdf0c8cf2
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 510617477
noncomputable def c210tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xead9969b0aa6a01da6c00ea80769b0aa6b665a6c2a9a800048c00000000602a938000180de4e000060004d8000cac
noncomputable def c210tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x170201aa6b69d93300eada764cc0000000c806a9ad9964cc03ab69da6c2a9a80764cc03aa01d93300ead9964cc
noncomputable def c210tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927786158512) c210tlll c210tllr
noncomputable def c210tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeada76625aa6b66598940ead996625aa6b69d9896a9a80766254d52000ec75d548003b1d26f2000ec740ea8076625
noncomputable def c210tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d533b32d55d54b2ccb55001ccb32d540070eccb55000169d9ce53548eccb5575523b32d55354b2ccb55
noncomputable def c210tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93939513) c210tlrl c210tlrr
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93939473) c210tll c210tlr
noncomputable def c210trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d54ced3b557552cb4ed5400732d3b554d533b4ed540070ed3b55001d3b32d553548ed3b5575523b4ed55354b2d3b55
noncomputable def c210trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7552000eb68002000bdc24d52000eb689bc8000382013601d99940020eccb6d4d520000e08002000058e
noncomputable def c210trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961704277) c210trll c210trlr
noncomputable def c210trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13548ed3ada4d533b32b69d54ceccada001d3b32b69d54b2ccada75523b32b680070eccada4d52cb32b6800732ccada
noncomputable def c210trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e04dd54ced3ada001d3b4eb6800732d3ada001c3b4eb69354b2d3ada7552cb4eb69354ced3ada
noncomputable def c210trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563168474) c210trrl c210trrr
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368372442) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630248789) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed665803b4ed365a63b4e76632cc1d98002c0018000), (unpackWindows 9 3 5 0x9b26f20756a9a800e75529aa40020000), c210t⟩
theorem c210tlll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlll.values = true := by
  decide +kernel
theorem c210tllr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tllr.values = true := by
  decide +kernel
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927786158512) c210tlll c210tllr (by decide +kernel) c210tlll_closed c210tllr_closed
theorem c210tlrl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlrl.values = true := by
  decide +kernel
theorem c210tlrr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlrr.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93939513) c210tlrl c210tlrr (by decide +kernel) c210tlrl_closed c210tlrr_closed
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93939473) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trll.values = true := by
  decide +kernel
theorem c210trlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trlr.values = true := by
  decide +kernel
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961704277) c210trll c210trlr (by decide +kernel) c210trll_closed c210trlr_closed
theorem c210trrl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trrl.values = true := by
  decide +kernel
theorem c210trrr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trrr.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563168474) c210trrl c210trrr (by decide +kernel) c210trrl_closed c210trrr_closed
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368372442) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630248789) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 510649477
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c3f3f7c3203c83010304c3c00c3c30f0f0cfd
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 510657477
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304c3d3c07f010307c010c07c3000c0c3030f3301
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30c0f2c3c803ef3f703203f70fd33f7c32
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 510577497
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1000700100c0c3030f0301
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c03ef00c0c300c80f230340cdc3370f2
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 510585497
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3c040c1c30430100c0c3030f3301
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30fc03030f0f2c33703203c803e
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 510609497
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c0c303c803e300c0c10034c3c00c003c0c04c0d
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 510617497
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00c0c303c80cd00c803e00343010304c3c00c0c300004c0d
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 510625497
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303c803ef00c0c100c0c3c0c04c0d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 510649497
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00c0c303c8cfdf3f403e30f43010304c3c00c3c30f0f3c3d
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 510657497
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c1f00430100c0c3030f3301
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c03ef00c0c3c0c80f2f0f40fdc3f70f2
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 510673497
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303c803ef00c0c100c0c3c0c04c3d
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 510561537
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc043fc3ff00fc00c03f030f0cfc
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c03e0f040f20fc80fe
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 510561577
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c0fe0fc803e0ff83010304cfc00c0c3c3ff00f2
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1790561597
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c803e030c30100c003c30f00c1
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 4350561597
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e030c0c100c0c3c0c040f2
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 8190561597
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033c0f200f833e3cf030100c033030f00c1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 9470561597
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e030c0c100c0c3c0c040f2
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 14590561597
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e030c0c100c0c3c0c040f2
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 17150561597
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00f8c3e030c0c100c0c3c0c040f2
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 20990561597
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043010304cfc00c03f030f0ffc
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc3fe0fc803e03f80c3
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22270561597
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fc3fe00f80fe030c0f203043c13ff003030f0cfc0c043f2
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 23550561597
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0fc803e030c3010304cfc00c0c3c3ff00f2
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 24830561597
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0c30fc803e0f0c3010304cfc00c0c3c3ff00f2
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 510729297
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c040f01cc0040301c0c04c00c3000400f0000c0c030c03c03001
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c10c03730c100f0703c10030700c133c043f01cfc0430c1
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200449) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fc800f2c03c803f2cc3370032c0c34c30d0c334c032
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0c30c3cc30c03c3c000c00c3300f800fec03fb00c3
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200449) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 510729477
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc04f00100c040f01c03c0c03c000c0c030003c33001
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d30f07c3c10c03730c13fc0400c10c30403c1
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc800f200fc8c3f2300cbc032f0c3430cdcc3373032
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c3cc30c03c330f0c00c3300f800fec03f830c3
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 510729497
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0403010cc073301003c300f0000c30030300c0c03c
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d00f04c3c13003430c1cfc0400c13030730c1
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f803f230fc8003ecc33400f200c34c30d0c334c0f2
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c30c30f30c300f0c00c3003fb00fecc00cc0c3
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 510753217
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00c0c3c3cb03203c803ec304f01030430100c0c01cc04c0d
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 510769377
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f013007c0100c000cc030301
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f0f200f80c330cbc323034032c0c80f2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 510769397
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00400cc0300010cc333000c303030c0f30
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d330400dc0340c10c073013c070c1
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8332ccc80f2c334032cc34f0d0337032
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c0c3c30c003c0f833eccfb003
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 510769577
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0f200f80c100c003c0c04c0d
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 510769597
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0f200f80c100c003c0c04c0d
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 510785217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc303c803e03040300c04c0d
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 8190793217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030cc0d00c030103040f2
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 20990793217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3034f0d33340c100c00f00c043c1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f030c3c300fc0fe0fc803e0cf83fe
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 510809297
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f013007c0100c3c30f030301
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c03ec00c0c3c0c80f230f4cfdf3f70f2
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 510809477
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f013007c0100c3c30f0f0301
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f0f200f80c3c0cbc3230f4cfdf3f40f2
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 510809497
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03030c0f233f7cfd00f80c130f7c3c00c3c300c07c3d
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 510825217
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c01f007301
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c03e030c0f230f7032f0cb0f2
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 510833217
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03ef00cc3d00c030103040f2
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 510849377
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f4ffd0cf4fc130f4f3d330430103040cc00c00f00f303c1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3030c3fecff8cc303f833eccf803e03c83f2c0fb0fe
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 510849397
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc004c01cf330cc0f300013fc03f0cfc30f000c00f033c00cc
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4f3d30f403dc0f433dcf04cc10f040c1cc04f01c304fc1
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ecfcb0f20fc803ecccb0320cc8ffd0ff73fd00c80f2
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0c303cc0c3fe03fb0fecff8f03
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 510849577
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c33ff40f20fc80c130f43fc00c00fc0c04cfd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 510849597
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c3f23ff40f200f80c130f43fc00c00fc0c04cfd
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 510865217
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c0fe0fc803e0ff8cfd3ff40c100c030130f40f2
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 8190873217
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033c0f200f833e0304c3d00c03300c04f3d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 20990873217
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40c100c03f00c043c1
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc3fe0fc803e03f80c3
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1790881237
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e030c0c100c000c0c040f2
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1790881257
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033c03ef0c80f230f80c100c800100c000c0c04c32
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1790881277
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf03c803e30f803230c830100c000c0307c32
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1790881297
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf30f80f200f800330c80c100c800100c000c0c07c32
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1790881337
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e030c0c100c000c0c040f2
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 1790881397
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf30f80f200f800330c80c100c800100c000c0c07c32
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1790881457
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbf0103070c10c0730100c003c3004f01
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf030f0c3033c03ef0c80f2c3c8c3e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 1790881537
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830103043c100f00fc00c00f00fc03fc
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0c30f0c0cf33f83fe00f8c3e03f8ffe
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1790881557
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e030c0c100c003c0c040f2
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1790881597
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e030c0c100c003c0c040f2
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 3070889217
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e030c00d00c030103040f2
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 3070929217
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e030c00d00c030103040f2
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 3071009217
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803d03f43fd0c040c100c00f00fc03c1
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0c30f0c0cf33f83fe00f8c3e03f8ffe
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 4350881217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e030c0f200c0301030403e
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 8190881217
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033cc3e0cf8f3e03040f200c03300c0403e
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 9470881217
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e030c0f200c0301030403e
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 10750881217
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf030c0cf3cfbc3e0cfbf3e00f80f233c80c100c03010cc8c3e
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 12030881217
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3c803e03c8f32fcc8cf2f0c803230c830100c00010304332
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c303030ff3e0cf8f3e000cc0f
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 14590881257
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbf0103070c10c0730100c0c0cc004f01
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff030f0c303fc03ef0c80f2c3c8c3e
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 14590881277
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032fc040c1c30730100c0c0c0c04f01
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff030f0c303fc03ef0c80f2c3c8c3e
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 14590881297
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1c0c8f01fc040c1f00430100c0c0c3007301
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0c3c30c0ff00f8c3ef0c80f2c3cb003
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 14590881337
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e30f80c30c040c100c000c30300f2
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 14590881377
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00f8c3e030c0c100c0c0c0c040f2
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 14590881457
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbf0103070c10c0730100c0c3cf004f01
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff030f0c303fc03ef0c80f2c3c8c3e
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 14590881537
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c103c8ffc0c040c103f0cfc00c03f030f03fc
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0c30f0c0ff33f83fe00f8c3e03f8ffe
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 14590881577
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03040f20fc8ffc00c0c3c33f0301
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fcffe03f8cfe0ff80c3
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 20990881217
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf80f20fc80c100c03f00c043c1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fcffe03f8cfe0ff80c3
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 22270881217
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fcffe33f83fe030cc3e0fc803e0f040300c040c103c80fe
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 23550881217
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f8ffe030c3f200f80c100c030103c8c3e
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 24830881217
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0c333f8ffe0f0c3f200f80c100c030103c8c3e
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1791057217
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc0f00fb03e030ccc10c3430100c303003040f2
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1791065217
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc0f00fb03e030ccc10c3430100c303003040f2
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1791073217
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc0f00fb03e030ccc10c3430100c303003040f2
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1791089217
noncomputable def c289tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f033cc0c0f0333c0cc30000c0c030030c0c330
noncomputable def c289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20ff04030d03c343cc100c0400c10c30433c1
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c289tll c289tlr
noncomputable def c289trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fe33cf8c0fe333f8cc3e000f8c03e030f8c33e
noncomputable def c289trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0c03c3c0f0cc3c33c30030c30c30f30c3fc3
noncomputable def c289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c289trl c289trr
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c289t⟩
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tll.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlr.values = true := by
  decide +kernel
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289trl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trl.values = true := by
  decide +kernel
theorem c289trr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trr.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c289trl c289trr (by decide +kernel) c289trl_closed c289trr_closed
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1791097217
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c300f300f800f2000f800c300c3400c10c3040c01000c0c03000c040332
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1791105217
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30100304ccf030fc0cff030cc0cf30000c0c030330c0c0f0
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2033c80f0d000c80c32000340c0d0f30433c10ff04030d
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030f00cccfe30ff8cffe30cf8cf3e300f80c3e330f8c0fe
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c300f0f03c330f0f30c33c30fc0c00c30c30c3fc3
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1791113217
noncomputable def c292tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0400c130fc0cff000004cf30303c0cc30000c0c03030cc0ccf0
noncomputable def c292tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2033c80f0d000c80c32000340c0d0f30433c10ff04030d
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c292tll c292tlr
noncomputable def c292trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c0c0330ff8cffe0000ccf3e303f8cc3e300f80c3e30cf8ccfe
noncomputable def c292trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c3fc30c03c3c0f0c30c3cc30cc0c3f030030c33c3
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c292t⟩
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tll.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlr.values = true := by
  decide +kernel
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trl.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trr.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1791137217
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc0f00fb03e030ccc10cf430100c303003040f2
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1791145217
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df30433d3cf40c100c30300c04cc1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f330fcc3303f03e33cbcf200f80c3
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1791153217
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc0f00fb03e030ccc10cf430100c303003040f2
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part124
