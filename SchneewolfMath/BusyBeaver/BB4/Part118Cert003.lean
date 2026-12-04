import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c281M : Machine 4 := unpackMachine4 5031433217
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc007300100cc03330cccc0cc300f0c33030000c03030030c33c30
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330dccc340cc10f3073cc10030430c1cf0043301ccc0730c1
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33308003e30c08c0c203308cc0200c08cccd303340ccd3000b0302
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3303c03330cccf333330cf80cfe030f8cc3e00cf8ccfe
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 6311433217
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00733300c0040330000c03030cc0c03330
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334330dccc343cc10c30730c1033073cc1
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8003e300f80cc203334cccd30008ccc2
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303f33330303f0333033f8ccfe00ccc3333
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 8871433217
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330010f0043330cccc030010f0c33c30000c03030cc0c00330
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc343cc1cf304330d0c30730c10cc073301003040cc1
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e300f8c0c203308ccc230008cc02303340ccd33334c302
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303c3333ccccc0c0f033f8ccfe330f8033e30cf80333
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 10151433217
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0043c01cccc000010c0073c3000cc33030000c030300f0c03330
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330d003343cc1cf304330d0c30730c10cc073301003040cc1
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc2000f8c302303080cc2300080c0203334cccd00008cc02
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3303c03330cccf333330cf80cfe030f8cc3e00cf8ccfe
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 12711433217
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0733010f0043001cc0073c010ccc33c3000cc33030000c030300f0c33330
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd30334330d0f0373c0dccc373cc10c0340cc10c30730c10f307300d
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf8c33e030f8003e300f8cc3e0330800c230308cc0233334c00230c08ccc2
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3303c000f0cccf33333003c3033cc0ccccfe303f80cfe000cc0333
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 15271433217
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc373cc10cc340cc10c30730c10f3073001cccc0300100cc000300c0c330300ccc000c1
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330ff3333030fc0333033f8ccfe0cccc033e000f8c03e30008c0cd03334cccd03308c33e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 16551433217
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3301cccc03001cc0040330000c03030cc0c03330
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc373cc10cc340cc10030430c1cc3043cc1
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e03308ccc2000f8c002303340ccd33334c0c2
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330ff3333030fc033330cf80cfe333f83333
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 19111433217
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc37330d0f30730c1033073cc1003043001cc0073030000c0303000cc030c1
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f0ccccccfe00ccf333330cf8c03e00cf80cc230334c002000f80cfe
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 21671433217
noncomputable def c289tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c289tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc043c01cf0043001003c030f0cc3c33001
noncomputable def c289tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c289tlll c289tllr
noncomputable def c289tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1033043cc1cf30430c10fc073f010030730c1
noncomputable def c289tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc34330dccc343c0dccf04300dcc0373c0d
noncomputable def c289tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c289tlrl c289tlrr
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c289tll c289tlr
noncomputable def c289trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30230f34c00233008cccd00334c0cd0333403cd
noncomputable def c289trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f8c03e030f8c3c2303080cc233308003e
noncomputable def c289trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c289trll c289trlr
noncomputable def c289trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0cfe333f800fe30cf80f3e33cf8c0fe
noncomputable def c289trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fcc03f030ff3f33ccccc0f330fccc003f
noncomputable def c289trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c289trrl c289trrr
noncomputable def c289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c289trl c289trr
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c289t⟩
theorem c289tlll_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlll.values = true := by
  decide +kernel
theorem c289tllr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tllr.values = true := by
  decide +kernel
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c289tlll c289tllr (by decide +kernel) c289tlll_closed c289tllr_closed
theorem c289tlrl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlrl.values = true := by
  decide +kernel
theorem c289tlrr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlrr.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c289tlrl c289tlrr (by decide +kernel) c289tlrl_closed c289tlrr_closed
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289trll_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trll.values = true := by
  decide +kernel
theorem c289trlr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trlr.values = true := by
  decide +kernel
theorem c289trl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c289trll c289trlr (by decide +kernel) c289trll_closed c289trlr_closed
theorem c289trrl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trrl.values = true := by
  decide +kernel
theorem c289trrr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trrr.values = true := by
  decide +kernel
theorem c289trr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c289trrl c289trrr (by decide +kernel) c289trrl_closed c289trrr_closed
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c289trl c289trr (by decide +kernel) c289trl_closed c289trr_closed
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 22951433217
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330010f0043330cccc030010f0c33c30000c03030cc0c00330
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc343cc1cf304330d0c30730c10cc073301003040cc1
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e300f8c0c203308ccc230008cc02303340ccd33334c302
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330fc3333ccccc0c3f033f8ccfe330f8033e30cf80333
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 25511433217
noncomputable def c291tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c291tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f010cc0733010fc043c01cfcc03001cc0073c01
noncomputable def c291tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c291tlll c291tllr
noncomputable def c291tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0d0cf0733c1cc0343cc10c30730c1033073cc1
noncomputable def c291tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333430cdcc33400cdccc343f0dcfc34c0cd
noncomputable def c291tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c291tlrl c291tlrr
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c291tll c291tlr
noncomputable def c291trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc233c08c0c203308cc020f3373ccd30008c302
noncomputable def c291trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3e00cf8c33e03cf80c3e30f08003e300f8cc3e
noncomputable def c291trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c291trll c291trlr
noncomputable def c291trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f30cccf3333003ccc3fe033f8ccfe00ff80333
noncomputable def c291trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfccc3f00cfcc03f033cc3cf3cf3cc0c3f
noncomputable def c291trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c291trrl c291trrr
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c291t⟩
theorem c291tlll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlll.values = true := by
  decide +kernel
theorem c291tllr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tllr.values = true := by
  decide +kernel
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c291tlll c291tllr (by decide +kernel) c291tlll_closed c291tllr_closed
theorem c291tlrl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlrl.values = true := by
  decide +kernel
theorem c291tlrr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlrr.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c291tlrl c291tlrr (by decide +kernel) c291tlrl_closed c291tlrr_closed
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trll.values = true := by
  decide +kernel
theorem c291trlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trlr.values = true := by
  decide +kernel
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c291trll c291trlr (by decide +kernel) c291trll_closed c291trlr_closed
theorem c291trrl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trrl.values = true := by
  decide +kernel
theorem c291trrr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trrr.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c291trrl c291trrr (by decide +kernel) c291trrl_closed c291trrr_closed
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1255433217
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc003e00ccc0cf30030400cd000c030300c004c002
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 7719449397
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f700200f8c0100c0c3030300c1
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 10279449397
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c002c00803e30040c100c0c3030300fd
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 7719449597
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304f3c3004f01ccc0f3000c0c300cc0c3c
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03e0cfb33ecc0b0c203f70fdc00803e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 10279449597
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0400c10ccf030010f00433300c0f00c30000c030300f0c03c3c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333cccc2000f80c3e00c08c302033f4c00233008c0c2
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 23079449597
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb6a300018f2500010019174b400000000c4016a35400002590010b000004010000174831005a7e100000d2469f84000034d0010b000191100000000000c000000257483006a33c00006460011d00018944
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4006257772da7c000d5e1c42da0095df8e10b6801898d7842da00d5df7e2da8c00095d5c000400000b0e0001095d22c38b69f0003615d0042c62576924b69f0002615d10b100000180800001895d212
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200811196339517) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x625725748000d006240009000180000), (unpackWindows 6 3 6 0x2da8cb69f10b68010b000100000), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200811196339517) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 7719473357
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e303c0fd000b0020004c0100c0c3000300c1
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 7719473577
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304c010cf333c3c04f3000f033000c0c30ccc303c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c33e00fb03eccf80c2c30b00203f70fdcc08cc2
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 11943473217
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03040fd00c0c303007002
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 12071473217
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303f00200f800303040fd00c0c303004002
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 12711473217
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3073001003040330000c03030cc0c03001
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x308c0fd3000bf03d0c0f7303d3c0f400fd
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fb30fe3c3f8c0fe300f8033e003f830fe
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03cc00f0c03ff0330c0cf30333c0cc000f
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 16679473537
noncomputable def c303tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x9d00018fac4b63d00018fac00004fd7f5da400004063f5da400004aeff5da400000afebb99000000c7ebb9900000000000180000890000699000000063f599000000dfebb990
noncomputable def c303tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x225b1fd7f5dbc8bdb1fd7f5dbc00089fd77fab44b62ffd77fab47b62ffd77fab4000890031fab44b62f0031fab400089c7ebfab44b62fc7ebfab47b62fc7ebfab47b62f0031fab4
noncomputable def c303tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2170697946337196) c303tlll c303tllr
noncomputable def c303tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x112dc7ebbfc46c5edc7ebbfc46c5ed00018fc40112dafebbfc46c5edafebbfc40112d063f5fc46c5ed063f5fc48bdb1063f5dbc225b1aeff5dbc8bdb1aeff5dbc0112d00018fc4
noncomputable def c303tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xfd77320100004000d3ea50008900000201000000000320100000c7eb3201000040031faf4225b10031faf46c5eddfebbfc44b62f000069d87b62f000069d88bdb10031faf4
noncomputable def c303tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18888727969732) c303tlrl c303tlrr
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 604392197676476) c303tll c303tlr
noncomputable def c303trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x89063f56ed4b62f063f56ed00089fd7f56ed4b62ffd7f56ed7b62ffd7f56ed7b62f0031f6d54b62f00000b618bdb1000d3ebd000890031f6d54b62f0031f6d57b62f00000b61
noncomputable def c303trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4afebb4ce00004c7ebb4ce013ab00000c1a6c7ab00000c1a00004063f54ce01124000003026c5f60000030200089aeff56ed4b62faeff56ed7b62faeff56ed000040000048e
noncomputable def c303trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2170637921507053) c303trll c303trlr
noncomputable def c303trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x8bdb1c7ebb7fe225b1dfebb7fe225b1afebb7fe8bdb1afebb7fe225b1c7ebb7fe8bdb1063f57fe225b1000187fe225b100000c628bdb100000c62225b1063f57fe8bdb1000187fe
noncomputable def c303trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x112d000188ff6c5ed000188ff6c5ed0031f8d70112dfd77f8d76c5edfd77f8d70112dc7ebf8d76c5edc7ebf8d70009d000065cf4b63d000065cf7b63d000065cf0112d0031f8d7
noncomputable def c303trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2460371477313534) c303trrl c303trrr
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 20936635598) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 604392093728445) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xfd77f0031fc7ebfdfebbc7ebbafebb00018aeff5063f5fd7f50000600000), (unpackWindows 12 4 5 0x7b63d4b63d0009d8bdb1225b17b62f4b62f6c5ed0112d000890000400000), c303t⟩
theorem c303tlll_closed : every (GhostNGram.checkLocal c303M c303S 3) c303tlll.values = true := by
  decide +kernel
theorem c303tllr_closed : every (GhostNGram.checkLocal c303M c303S 3) c303tllr.values = true := by
  decide +kernel
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 3) c303tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2170697946337196) c303tlll c303tllr (by decide +kernel) c303tlll_closed c303tllr_closed
theorem c303tlrl_closed : every (GhostNGram.checkLocal c303M c303S 3) c303tlrl.values = true := by
  decide +kernel
theorem c303tlrr_closed : every (GhostNGram.checkLocal c303M c303S 3) c303tlrr.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 3) c303tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18888727969732) c303tlrl c303tlrr (by decide +kernel) c303tlrl_closed c303tlrr_closed
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 3) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 604392197676476) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trll_closed : every (GhostNGram.checkLocal c303M c303S 3) c303trll.values = true := by
  decide +kernel
theorem c303trlr_closed : every (GhostNGram.checkLocal c303M c303S 3) c303trlr.values = true := by
  decide +kernel
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 3) c303trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2170637921507053) c303trll c303trlr (by decide +kernel) c303trll_closed c303trlr_closed
theorem c303trrl_closed : every (GhostNGram.checkLocal c303M c303S 3) c303trrl.values = true := by
  decide +kernel
theorem c303trrr_closed : every (GhostNGram.checkLocal c303M c303S 3) c303trrr.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 3) c303trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2460371477313534) c303trrl c303trrr (by decide +kernel) c303trrl_closed c303trrr_closed
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 3) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 20936635598) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 3) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 604392093728445) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 16679473597
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c0103040fd30f3c3c00c0c30f0c0c01
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccff30fbc3ec00bc0200f8c3f
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 20519473337
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070cc3004f01ccc0f3000c0c300cc00cc
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cff03e0cfb33ecc0b0c203f70fdc00803e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 20519473357
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c30730130043013c04f30033033000c0c30ccc30cc
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3fc0f833eccf80c2c30b00203f70fdcc0803e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 20519473377
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33040fd0304c013c070c1033000cc030c3000c30303cc30cc
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc33e00fb03eccfb3023c08c02000b0020c0b0c2
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 20519473537
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f043ffc0cff00ffc0c00400fc0c3f003f0000c0303003fc003fc
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0c0fcf03f3c3fc003e00ff83ffd0c3f433fd300080ffe
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 23655473217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330ff00200f80fe0304c3d00c0c3030040fd
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 24295473217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc00bc3d03f4cfd30040c100c0c30f0c0c3d
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3330ffc3f0ff8ffe03f8cfef3fbffe
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 24871473217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f4c0020fc0400c1003f43f300c0040c30000c030300f0c03c01
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc303f0f0fc3f3f000f80c3e03c08cf0230f0803c3
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 25383473217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3e00ff83ffd0c3f433fd3000800c103f040ff0000c030300c00400fd
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff00ffc33ff03ffc00ff0c3fc303f00fcc0ff33c0fcf0ff
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 25511473217
noncomputable def c313tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f4c0fd3c0f43fc1cc0f7f03d033043001003073030000c0303003cc033c1
noncomputable def c313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc3f830fe03cf8c0fecc3f8c00203f083ffd0cff733fdcfff4003e
noncomputable def c313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c313tll c313tlr
noncomputable def c313trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc00ff0c0fc3ff3cffcf303fccfcc03f30cfccf03303ff8cffefc0cc0ff3
noncomputable def c313trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fff3fffccfff3cffc0fff0fffcc3ff0cffcf0ff0c3ff30ff00fff33ff
noncomputable def c313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c313trl c313trr
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcfcc3300), c313t⟩
theorem c313tll_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tll.values = true := by
  decide +kernel
theorem c313tlr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tlr.values = true := by
  decide +kernel
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c313tll c313tlr (by decide +kernel) c313tll_closed c313tlr_closed
theorem c313trl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trl.values = true := by
  decide +kernel
theorem c313trr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trr.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c313trl c313trr (by decide +kernel) c313trl_closed c313trr_closed
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 10279489297
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf30ff003330cc3cc03f000c303030c33f0
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4fc130f4f3d33043c13c040c1c3073c1
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c200f8302cc0b0c23ff400233f43fdcff7002
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cfc3f83fe0cfb33e03fb3fe
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 16679489297
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30430013c00403f0000c030303c0c003cc
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc303e00ffbc002003f430fd30008003e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 23079489297
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f333f03fc00ccccc0f3000c0c300cc03f0
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f73c13f04c3dc304cc13004f0103043c1
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c200f80c2c3083c23ff700233f43fdcff7302
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ffc3f83fe0cfb33e03fb3fe
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 103489397
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30c0103043f000c0c3003c00cc
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ffb00203f4cfd3ff403e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 167489397
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040cc00c0c300fc03cc
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ffb00203f4cfd3ff403e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 231489397
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f333f03fc00ccccc0f3000c0c300cc03f0
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b302030b0c2cff4ffdc3f4cfd0ff7002
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3fe0c0f30303fb0fec0f833eccf83fe
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 423489397
noncomputable def c320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330ff0003300c3cc03f000c303030c33f0
noncomputable def c320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43c1cf04fc103070c1cf30c013c04cc1
noncomputable def c320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c320tll c320tlr
noncomputable def c320trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb302c30b3c2cff4ffdc3f4cfd0ff7002
noncomputable def c320trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c320trl c320trr
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320tll_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tll.values = true := by
  decide +kernel
theorem c320tlr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tlr.values = true := by
  decide +kernel
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c320tll c320tlr (by decide +kernel) c320tll_closed c320tlr_closed
theorem c320trl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trl.values = true := by
  decide +kernel
theorem c320trr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trr.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c320trl c320trr (by decide +kernel) c320trl_closed c320trr_closed
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 487489397
noncomputable def c321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cc0fc33f03fc00f0c3c0c3000c30303cc0cf0
noncomputable def c321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0403d33043c1cf04f010307001cf3000130070c1
noncomputable def c321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c321tll c321tlr
noncomputable def c321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b3023ff4002c008cfd0ff40fd30f4f3dc3f73fd
noncomputable def c321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf030ffb3fe0c0f33e03fb03ecf0803e0cfb0fe
noncomputable def c321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c321trl c321trr
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c321t⟩
theorem c321tll_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tll.values = true := by
  decide +kernel
theorem c321tlr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tlr.values = true := by
  decide +kernel
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c321tll c321tlr (by decide +kernel) c321tll_closed c321tlr_closed
theorem c321trl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321trl.values = true := by
  decide +kernel
theorem c321trr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321trr.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c321trl c321trr (by decide +kernel) c321trl_closed c321trr_closed
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 551489397
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3303cc003300c03303f0cfc0c3000c30303cc0ff0
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f73c13f04c3dc304cc13004f0103043c1
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c322tll c322tlr
noncomputable def c322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecc0b0c2cf08002c00b3fd33f43fd3ff4c02
noncomputable def c322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trl.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trr.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 615489397
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0400fd0f0043f010030403f000f303c30000c030300fcc03001
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c0f03030f803fe0000ccf0230f08c002033f43cfd33008003e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 743489397
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043cc30040c10fc0ff000c0c3033c00cc
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300f80fe0ff8ffd03f4cfd0ff7002
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 871489397
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f40fc1003f43f010c0043c01003040f0c000300c0c0fcc000300c0c03c3000fc003cc
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33000cc0c33030f833c2000f803fe0fc083c0233c0830020f3f4c00233008c3c2
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 1063489397
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3303f0cfc0ff003c30f000c0c303cc0cf0
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f43c1cf04fc103070c1cf30c013c04cc1
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b002cc0b0c20ff73fd03f70fd33f4ffd
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3fe0ccf33303fb0fec0f833eccf83fe
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 1127489397
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf300ccc3303cc0fc33f000c0c303cc0ff0
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dcf04fc130f4cc13c040c1c3043c1
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c327tll c327tlr
noncomputable def c327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb302c30b3c2cff4ffdc3f4cfd0ff7002
noncomputable def c327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trl.values = true := by
  decide +kernel
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trr.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 1191489397
noncomputable def c328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cc3fc030ccc30f300fc033000c0c30ccc33f0
noncomputable def c328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf40fdcf04fc130f70c13304f01cf30c0103043c1
noncomputable def c328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c328tll c328tlr
noncomputable def c328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec308cc2cf0b002cc0b3fd33f43fd3ff40c2
noncomputable def c328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330ffb3feccf80fec3f8033
noncomputable def c328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c328trl c328trr
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c328t⟩
theorem c328tll_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tll.values = true := by
  decide +kernel
theorem c328tlr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tlr.values = true := by
  decide +kernel
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c328tll c328tlr (by decide +kernel) c328tll_closed c328tlr_closed
theorem c328trl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328trl.values = true := by
  decide +kernel
theorem c328trr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328trr.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c328trl c328trr (by decide +kernel) c328trl_closed c328trr_closed
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 1255489397
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400c103f0400fd00f300fcc000c0303000fc03001
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f3000f803fe0cff43ffd300080ffe
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 16679489497
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f0430013cff3f3fcfc00403f000ff0f030000c03030fc0c033fc
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0fffc0f803fe0c3ffc002000fbf0fd0c3f4f0fd30008f03e
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 103489597
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0c300fc03fc
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb00203f4cfd3ff403e
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 167489597
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040fc00c0c300fc03fc
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb00233f43fd3ff403e
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 231489597
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0c300fc03fc
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb00203f4cfd3ff403e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 423489597
noncomputable def c334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fc3fc033cccf0f300fc033000c0c30ccc33f0
noncomputable def c334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43c1cf04fc103070c1cff0c013c04cc1
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c334tll c334tlr
noncomputable def c334trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb302c30b3c2cff4ffdc3f4cfd0ff7002
noncomputable def c334trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c334t⟩
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tll.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tlr.values = true := by
  decide +kernel
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trl.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trr.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 487489597
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f33f033c03f03fc0f3003c033000c0c30ccc30f0
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f04c3d33043c1cf04f010304301cff0c01cc070c1
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c23ff7002cc08cfd0ff40fdccf4f3dc3f73fd
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc30ffb3fe0f0f33e03fb03ecf0803e0cfb0fe
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 551489597
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc00f303c03f03f0cfc0c3000c30303cc0ff0
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f73c13f04c3dc304cc13004f0103043c1
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e3c0b0c2cf0b0020c0b3fd33f43fd3ff7302
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 615489597
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfd003f430fd003043c010fc040fc103ff003f000ff03c30000c030300fcc03001
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30300c0f0303ff80c3e00ff8000333f08cf0230f08c0020cff43ffd33008003e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 807489597
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0c300fc03fc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb00203f4cfd3ff403e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 1063489597
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0c300fc03fc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb00203f4cfd3ff403e
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 1127489597
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0c300fc03fc
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb00203f4cfd3ff403e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 1191489597
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fc3fc033cccf0f300fc033000c0c30ccc33f0
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf40fdcf04fc130f70c13304f01cff0c0103043c1
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e0f0b3c23f0b002cc0b3fd33f43fd3ff70c2
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1255489597
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0c300fc03fc
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb00203f4cfd3ff403e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 39505217
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf8c0fe00f0800fd30008003e0cf0400c1033040f30000c030300c007303d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 103513237
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fdc00803e0330c0100c0c3000300c1
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 103513257
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3c0080fd000803e0304001300400c00c0c30033003d
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 103513277
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f700200f8c0100c0c3003300c1
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 103513337
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f010304f30033033000c0c30ccc30cc
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c33eccf83c3c30803ec3f7002cc0b03e
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 103513357
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c30730130043013c04f30033033000c0c30ccc30cc
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f33ec0f833e0f0c0c2c30b00203f70fdcc0803e
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 103513377
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33040fd0304c013c070c1033000cc030c3000c30303cc30cc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3ccfb03e0cf83c3c30b3023c08c02000b0020c0803e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 103513597
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f700200f8c0100c0c3003f00c1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 167513217
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f00200f80c100c0c3030040fd
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 7911513217
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f70c13304f3d3c04f30300433000c0c30ccc00c1
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f3c3c3f83c33f0c33eccf803ecc0b0c2c0f80fe
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
