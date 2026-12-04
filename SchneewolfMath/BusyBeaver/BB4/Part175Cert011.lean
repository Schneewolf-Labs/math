import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c761M : Machine 4 := unpackMachine4 11747901217
noncomputable def c761tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c7cc310f0c73c31030c70c31000c030303c0c0cc31
noncomputable def c761tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c34030dc0c34c30df0cc400f100cc7033130cc700f1
noncomputable def c761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c761tll c761tlr
noncomputable def c761trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30b33023cc0bf30200008c002c033430cdcc3343302
noncomputable def c761trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fcc00cc0c3f030f0003c00f8303e0000c3003
noncomputable def c761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c761trl c761trr
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c761t⟩
theorem c761tll_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tll.values = true := by
  decide +kernel
theorem c761tlr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tlr.values = true := by
  decide +kernel
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c761tll c761tlr (by decide +kernel) c761tll_closed c761tlr_closed
theorem c761trl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761trl.values = true := by
  decide +kernel
theorem c761trr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761trr.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c761trl c761trr (by decide +kernel) c761trl_closed c761trr_closed
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 14307901217
noncomputable def c762tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c313f0c4cc31f30c43c313c0c00c31000c03030cc0c30c31
noncomputable def c762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f100c34f331fccc400f1f0cc4333100cc7033130cc73331
noncomputable def c762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c762tll c762tlr
noncomputable def c762trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333023cc0830cdcc3343302c0334c0cd30c37c30d00337c0cd
noncomputable def c762trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fcc0c3f030cc03ffc30b003e0c30b30c23c308303e
noncomputable def c762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c762trl c762trr
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c762t⟩
theorem c762tll_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tll.values = true := by
  decide +kernel
theorem c762tlr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tlr.values = true := by
  decide +kernel
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c762tll c762tlr (by decide +kernel) c762tll_closed c762tlr_closed
theorem c762trl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762trl.values = true := by
  decide +kernel
theorem c762trr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762trr.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c762trl c762trr (by decide +kernel) c762trl_closed c762trr_closed
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 15587901217
noncomputable def c763tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c4cc31f30c43c31cc0c40c31000c030303c0c30c31
noncomputable def c763tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3700f100c37030d30cc7c331ff0c40331c0cc400f1
noncomputable def c763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c763tll c763tlr
noncomputable def c763trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc08f0020cc0b3302cc33400020033700cd0c3370002
noncomputable def c763trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ff000cc0c3f030c303e0c30b30c2c00f80003
noncomputable def c763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c763trl c763trr
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c763t⟩
theorem c763tll_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tll.values = true := by
  decide +kernel
theorem c763tlr_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tlr.values = true := by
  decide +kernel
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c763tll c763tlr (by decide +kernel) c763tll_closed c763tlr_closed
theorem c763trl_closed : every (GhostNGram.checkLocal c763M c763S 2) c763trl.values = true := by
  decide +kernel
theorem c763trr_closed : every (GhostNGram.checkLocal c763M c763S 2) c763trr.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c763trl c763trr (by decide +kernel) c763trl_closed c763trr_closed
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 2) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 16867901217
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c7cc310f0c73c31030c70c31000c030303c0c0cc31
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30dc03c4030dc0c37c33100cc7033130cc400f1
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0b30020cc0b3302cc33400020033700cd0c3370002
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f3000cc0c3f030c303e0c30b30c2c00f80003
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 18147901217
noncomputable def c765tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c7cc310f0c73c31030c70c31000c030303c0c0cc31
noncomputable def c765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30dc03c4030dc0c37c33100cc7033130cc400f1
noncomputable def c765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c765tll c765tlr
noncomputable def c765trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc083302ccc08f302cc33400020033700cd0c334c002
noncomputable def c765trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc00cc0c3f030c0003cc30b003e0c0fb0003
noncomputable def c765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c765trl c765trr
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c765t⟩
theorem c765tll_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tll.values = true := by
  decide +kernel
theorem c765tlr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tlr.values = true := by
  decide +kernel
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c765tll c765tlr (by decide +kernel) c765tll_closed c765tlr_closed
theorem c765trl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trl.values = true := by
  decide +kernel
theorem c765trr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trr.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c765trl c765trr (by decide +kernel) c765trl_closed c765trr_closed
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 21987901217
noncomputable def c766tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800391d0000000ca040000e4a281000001c9455d1b8000180000000006000538000180638e0000602b1b8000180
noncomputable def c766tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab2a00262c4aca80098b18b2a00262c62c700098b18b1c000e476ac7000391d2b1c00262c6ac700098b1
noncomputable def c766tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740613437725) c766tlll c766tllr
noncomputable def c766tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560e4aab92b2b252a2c62cac94a8b1ab2b252a2c6b18c94a8b10163252a2c4b18c94a8b18c63252a2c5958c94a8b1
noncomputable def c766tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x655801caae63160072ab9ac5801caae40560072ab98c58392aae6b160e4aab96558392aae4b160072ab9
noncomputable def c766tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761834810041) c766tlrl c766tlrr
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 747940017) c766tll c766tlr
noncomputable def c766trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b160e4a55501583929554b160e4a5558c5839295562ca80725458b1c01c9516ac700725452b2a01c9516aca8072545
noncomputable def c766trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16239298a98e88000ba665620002e98ac7000038e63a2000e575958800395d000a0000e3aac7000038e
noncomputable def c766trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741087352149) c766trll c766trlr
noncomputable def c766trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaca800364a8b2a01c98aaaca807262a8b1c000d928002807262a8c6239298aab188e4a62a656239298a8aca807262a
noncomputable def c766trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6558000dd2eb16007272b0158000dd2cb16007272bab2a000d9298e6000048f6558000123e316007272b
noncomputable def c766trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390820402762) c766trrl c766trrr
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762505897514) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740613891397) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439280018000), (unpackWindows 19 3 5 0x156562ca9595656358c6318963163a202c6ac7458e2b1ccab2b16462c2c5802b00028000), c766t⟩
theorem c766tlll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlll.values = true := by
  decide +kernel
theorem c766tllr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tllr.values = true := by
  decide +kernel
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740613437725) c766tlll c766tllr (by decide +kernel) c766tlll_closed c766tllr_closed
theorem c766tlrl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlrl.values = true := by
  decide +kernel
theorem c766tlrr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlrr.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761834810041) c766tlrl c766tlrr (by decide +kernel) c766tlrl_closed c766tlrr_closed
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 747940017) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trll.values = true := by
  decide +kernel
theorem c766trlr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trlr.values = true := by
  decide +kernel
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741087352149) c766trll c766trlr (by decide +kernel) c766trll_closed c766trlr_closed
theorem c766trrl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trrl.values = true := by
  decide +kernel
theorem c766trrr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trrr.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390820402762) c766trrl c766trrr (by decide +kernel) c766trrl_closed c766trrr_closed
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762505897514) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740613891397) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 23267901217
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c31330c7cc310f0c40c31000c030303c0c30c31
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3400f1c03c4c331ff0c40331c0cc7c331
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0b30cd0cc0b00cd30c37c30d0033430cd
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fcc0c3f030f003efcc0830c2cc308303e
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 24547901217
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3100cc73c31f30c43c313f0c40c31c30c73030000c030303c0c0cc31
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c37c30dc03c4030dc0c34f331fccc4333130cc7c331cccc400f1
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c768tll c768tlr
noncomputable def c768trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc308f0c23cc0bf3020c30b30cd0cc0bc0cdc0334c0cd0c3373302
noncomputable def c768trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03fcc30cf0c3fc30cc0c3f030fc03ec00f8c03e0c0f830c3
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trl.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trr.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 1571901217
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100c37fc31cf0c4fc31003c4cc31f30c40c31000c0f030c30c43c31
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030f000ffcc08303e3030c3302ccc0830cd30c37c30dcc334f302
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 2851901217
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030dc03c4030dff0c73c313f0c400f1f30c70c31330c40031000c0f030030c43c31
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f3030fc0c3c000c303e0000cc0033cc083302ccc0b30cdf0c3430cd0c00bf302
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 4131901217
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc37030d003c4fc31ff0c700f10f0c4cc31f30c40c31000c0f030c30c73c31
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c3c003c0003fcc08303e3030c3302ccc0b30cdf0c3430cd00008f302
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 7971901217
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31ffc0031c0c7330fcc3c3000c30300cc3cf0
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc37c0d0c3730d003700dc3c4cf1f3c4c0d
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbf0230fbc3e300bc02f334fcdff34f02
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f3c3003c30f030f0c3c00c303cc0c3c3
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 14371901217
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c313f0c4cc31f30c43c313c0c00c31000c03030cc0c30c31
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f100c34f331fccc400f1f0cc4333100cc7033130cc73331
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333023cc0830cdcc3343302c0334c0cd30c37c30d00337c0cd
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ffc0c3c00fcc03ffc308303e0c30b30c23c308c0c3
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 15651901217
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030dc03c4030dff0c73c313f0c400f1f30c70c31330c43031000c0f030030c43c31
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f3030fc0c3c000c303e0000fc0033cc083302ccc0b30cdf0c3430cd3c00bf302
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 16931901217
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30d00c37030d003c4fc31ff0c700f10f0c4cc31f30c40c31000c0f030c30c73c31
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf030f003f3000c0003c000cc0c3fcc0b33023cc0830020c33730cd0cc08303e
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 22051901217
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f100c37fc31003c4c0f10f0c73c31000c0f030030c4fc31
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c3c00fc303ecc0f8c0c30cc08f302f0c3430cdcc337f302
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 2979901217
noncomputable def c777tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x374545400000032810000e8a8a040000e8a281000a01ba2c0acc806e8b000000000600053800018045ce00006026cc806e8b0
noncomputable def c777tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2739ba2a9b1000ae8aa6c4059ba2a9b12ce6e8aa6c4b360e8aca1000a000e87588b8003a1d01583a2b2867360e8aca1
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 476437) c777tll c777tlr
noncomputable def c777trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16637458a8002800038e622e0000e380028dd162a01583745594b360dd15659b10000eee4ac4007455d9b1001d15767360dd1565
noncomputable def c777trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x199600037532cd801b911e736006e4470158000dd4e6cc807462a9ce637458a8002807462a2b3201d18a8056006e447
noncomputable def c777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771363771946) c777trl c777trr
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739808132025) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x741ba201b80018000), (unpackWindows 13 3 5 0x4d992b32c45e7399673016739b0b3600ac9b1056200028000), c777t⟩
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tll.values = true := by
  decide +kernel
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlr.values = true := by
  decide +kernel
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 476437) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777trl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trl.values = true := by
  decide +kernel
theorem c777trr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trr.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771363771946) c777trl c777trr (by decide +kernel) c777trl_closed c777trr_closed
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739808132025) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 4259901217
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe55715000001e1c54000000328100012ab8a040000f0e281e7d600036800028072ac000000000600055800018067180022a620cb8372ac0
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x67180000c08b066f0ebf1fc19bc3afc60ce037877d83380457ec4b066e5575d673e006f0b40584aaefb187e12abbec7f066e5575d
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671104045) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3f060003e4a2c18006f928002807883a832e0de20e8b060003e4a000bb9560e8b0fee5583a000a39560e8b0f8e5583afc3e39560ebf0fee5583a
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x833800019be1f803726570160000e58d978001b963016001c995e1f80072657673e002175b8c300004038338000183c0580372657
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4330937761354) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xd837800f1b95472a837200e400200018000), (unpackWindows 12 3 5 0x673ff87cb0fc19c832f0fc0058338cfc1858300028000), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671104045) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4330937761354) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 5539901217
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc7c310cc7031ffc003130c7f30ccc0f30f0c0030c0c0c300cc3cf0
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdfc340cdcc37c0d0c34f0dc037cf100370f1fcc40f133c4c0d
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ef0f8f3eff0bcc23f08c3efc0bc023c0bfcdf334fcd3008cc2
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f00f0c3c0cfcf0f0c30f0f303c00c303030c00f
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 8099901217
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd0c3433103c40cdffc3f30f3c3c3000c0c303cc0031
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fc30f3c3cc3cf3ec00cfc23c08cc230fb303
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 9379901217
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ff000c4c313cc3f3000c0c30f0c3cf0
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33430d3c37f0d0034c0d3cc7f3103c7c0d
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bf02330bcc2300bc02f334fcdff34f02
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcc0f0c330f8f3ec00f3c3
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 10659901217
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd0c3433103c40cdffc3f30f3c3c3000c0c303cc0031
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fc30f3c3cc3cf3ec00cfc23c08cc230fb303
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 15779901217
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7454a281000001ba2a28162727bd2f4bb86272700074bb8627271d2f4bb8000000000328100005a3a2e8b0000b300e8e8b062727000001800000000000180000a700000180000050006e8b0000b3a5e8e8b0
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xaca5e8ad25000051d15a9b12b13900e97a1d2b139a5e97a1d000ac00e8ad2500000000745150000500003a1d0000000dd15150000000e8a28100000a3a2a51500000745d15152b13900003a1d
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2342691457) c783tll c783tlr
noncomputable def c783trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x500dd162a00005745d162a2b1390000038e01589bd2f4565000050000038e00005a3a2a62a00005bd1d154d015890007456501589bd1d1cb90158900003cb9015891d1d1cb9000051d1d154d015891d2f4565
noncomputable def c783trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xaca3a2e4c7000ac000037530166c1d2f472b0166cbd2f472b000ac0006e4c7000ac1d1d172b000acbd1d172b000b300e8a66a2b13900e8e3c62b139a5e8e3c6000b3a5e8a66a0166c0007472b
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21475313194) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24647150001) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 4 5 0xa5e9700e97bd2f41d2f400074bd1d11d1d1745d100dd1a5e8e00e8ea3a2e0006ea5e8a00e8aa3a2a0000300000), (unpackWindows 6 4 5 0x2b139000b3000ac015890000500000), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2342691457) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trl.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trr.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21475313194) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 3) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24647150001) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 17059901217
noncomputable def c784tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f3303f0c3fc300ccc3f0300f0c33030000c030303c0c33c30
noncomputable def c784tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc43331cf0c4fc31ff0c7f031030c73031000c430313c0c43c31
noncomputable def c784tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c784tlll c784tllr
noncomputable def c784tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034cc0dcc034f00dfc034c00df003400f13ccc7f33100034300d
noncomputable def c784tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc3400cd0cc37330d3cc34030d30c34fc0d0f0373c0dff037c30d
noncomputable def c784tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c784tlrl c784tlrr
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c784tll c784tlr
noncomputable def c784trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f337fccdf33343ccdcf337f0cd0333730cdf033430cd3c334cccd
noncomputable def c784trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0830c20cc0b33023cc0b3c023f00bf002cc008f0020f00bfc02
noncomputable def c784trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c784trll c784trlr
noncomputable def c784trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3300fcc030f0f8c003f000cfcc2ff3083cc23c30bf0c2cf308303e
noncomputable def c784trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ff0cffc03f330ffcc3f3330fccc3f0c0cc0c3f030cc03f
noncomputable def c784trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c784trrl c784trrr
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c784t⟩
theorem c784tlll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlll.values = true := by
  decide +kernel
theorem c784tllr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tllr.values = true := by
  decide +kernel
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c784tlll c784tllr (by decide +kernel) c784tlll_closed c784tllr_closed
theorem c784tlrl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlrl.values = true := by
  decide +kernel
theorem c784tlrr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlrr.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c784tlrl c784tlrr (by decide +kernel) c784tlrl_closed c784tlrr_closed
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trll.values = true := by
  decide +kernel
theorem c784trlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trlr.values = true := by
  decide +kernel
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c784trll c784trlr (by decide +kernel) c784trll_closed c784trlr_closed
theorem c784trrl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trrl.values = true := by
  decide +kernel
theorem c784trrr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trrr.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c784trrl c784trrr (by decide +kernel) c784trrl_closed c784trrr_closed
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 20899901217
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd0c340cd0cc7ff000c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffcf0f303c30f03f3cf8fc230f8f023f34c02330b003
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 22179901217
noncomputable def c786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc3f0f00fcc0f330fccc0ff30ff0c03c303f0c0f030000c03030fc0c03330
noncomputable def c786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33430cd0cc340c0d00c343f0d0c3c40331003c40031fcfc3fff0030c43cf1
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c786tll c786tlr
noncomputable def c786trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f83c3e0f3083f020c308303e0f008ffcd0c008fccd033343ccd3cf343302
noncomputable def c786trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3f300fcc3c333f0ccc3f3030cc30333c0cc0033ccf8ff3e3300cccc3
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c786t⟩
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tll.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlr.values = true := by
  decide +kernel
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trl.values = true := by
  decide +kernel
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trr.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 23459901217
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd0c3433103c40cdffc3f30f3c3c3000c0c303cc0031
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fc30f3c3ccfcf3ec00cfc23c08cc230fb303
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 1763901217
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7c0f1cccc4f331fccc4fc31ff0c4f030000c30030030c43331
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030fc00f0c0fb303e3030ff3023c30b30cdf0c3430cd0cc0bf0c2
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 3043901217
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c313c0c7f031030c43031000c0f030c00c73031
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7f331003c733313f0c7fc310ccc4f331
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333023c00bf0020cc0b30cdc0c37c30d0c3343002
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0c3f030cc0033c30bf0c20c0fbc003
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 4323901217
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30c4f031fc0c40c31c00c43031000c0f030000c73031
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30dfccc400f1c03c733313f0c7fc310ccc4f331
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c790tll c790tlr
noncomputable def c790trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333023c00bf0020cc0b0002f0c3430cdcc3343002
noncomputable def c790trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00ff000cc0c3f030c00033c30bf0c20c0f8c003
noncomputable def c790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c790trl c790trr
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790trl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790trl.values = true := by
  decide +kernel
theorem c790trr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790trr.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c790trl c790trr (by decide +kernel) c790trl_closed c790trr_closed
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 8163901217
noncomputable def c791tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ff000c4c313cc3f3000c0c30f0c3cf0
noncomputable def c791tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33430d3c37f0d0034c0d3cc7f3103c7c0d
noncomputable def c791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c791tll c791tlr
noncomputable def c791trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bf02330bcc2300bc02f334fcdff34f02
noncomputable def c791trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcc0f0c330f8f3ec00f3c3
noncomputable def c791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c791trl c791trr
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tll_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tll.values = true := by
  decide +kernel
theorem c791tlr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tlr.values = true := by
  decide +kernel
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c791tll c791tlr (by decide +kernel) c791tll_closed c791tlr_closed
theorem c791trl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791trl.values = true := by
  decide +kernel
theorem c791trr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791trr.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c791trl c791trr (by decide +kernel) c791trl_closed c791trr_closed
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 14563901217
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f331fccc40c31000c330303c0c03331
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc303e3030cf0c2f033430cd0cc0bf0c2
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 15843901217
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4030d3ccc43331cccc7f3313f0c7f031030c73031000c0f0303c0c7fc31
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c3f00ffc003fc308303e3030c3302fcc08f0020c33730cdfc008f0c2
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 17123901217
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30dfccc400f1cccc7fc310ccc4f331030c4f031fc0c43031000c0f030cc0c4fc31
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03f3030fc0c33000ff0c20c0fbc003fcc0bf0020cc0b30020c33730cd3c008f0c2
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 20963901217
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ff000c4c3133c3cf000c3c30fcc0ff0
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d0034c0d3cc7f3103c7c0d
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bf02330bcc2300bc020f34fcdff34f02
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcc0f0c330f8f3ec00f3c3
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 22243901217
noncomputable def c796tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7251500003928a04000294a5150001252945400000032810000000060005380001808c6e0000600000294a281
noncomputable def c796tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58c94a5452c62a529516318a94a545000b2529514002a94a545000a01ba2c4002a94e8b1000b253a2c4058a94a545
noncomputable def c796tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103261) c796tlll c796tllr
noncomputable def c796tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5880098d1016201c9514b1880725458c6201c9514b188e4a5458c6325295140028e4a545016239295163188e4a545
noncomputable def c796tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2318c94e8d18c62a53a344058c94e8d12c63253a344058a94e8d18c620026344b18806e8d18c6201ba344b18a94e8d1
noncomputable def c796tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762490951889) c796tlrl c796tlrr
noncomputable def c796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762567763269) c796tll c796tlr
noncomputable def c796trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c94a62a2c620002e9a3188000ba6000aa5298aa318800395d2c62393a3463188e4e8d12c62000e574002800038e
noncomputable def c796trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x588e4aa3a0163252a8e8b18c94aa3a8c63252a8e8b18a94aa3a0162000e8ea3188003a3a0162a52a8ea318a94aa3a
noncomputable def c796trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671557162) c796trll c796trlr
noncomputable def c796trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56494a72b0158a529cacb1a294a72b8c68a529cacb1a000048f8c62392a8e8b188072a3a8c6201ca8ea31a000048f
noncomputable def c796trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c68000dd2e31a007272b0158000dd2e31a0e4a72b8c692529cac0560e4a72b2c683929cacb1a007272b
noncomputable def c796trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762970416939) c796trrl c796trrr
noncomputable def c796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762505898554) c796trl c796trr
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23771539665) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e4a9294a5280018000), (unpackWindows 5 3 5 0x46312c6202c40028000), c796t⟩
theorem c796tlll_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tlll.values = true := by
  decide +kernel
theorem c796tllr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tllr.values = true := by
  decide +kernel
theorem c796tll_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103261) c796tlll c796tllr (by decide +kernel) c796tlll_closed c796tllr_closed
theorem c796tlrl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tlrl.values = true := by
  decide +kernel
theorem c796tlrr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tlrr.values = true := by
  decide +kernel
theorem c796tlr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762490951889) c796tlrl c796tlrr (by decide +kernel) c796tlrl_closed c796tlrr_closed
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762567763269) c796tll c796tlr (by decide +kernel) c796tll_closed c796tlr_closed
theorem c796trll_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trll.values = true := by
  decide +kernel
theorem c796trlr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trlr.values = true := by
  decide +kernel
theorem c796trl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671557162) c796trll c796trlr (by decide +kernel) c796trll_closed c796trlr_closed
theorem c796trrl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trrl.values = true := by
  decide +kernel
theorem c796trrr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trrr.values = true := by
  decide +kernel
theorem c796trr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762970416939) c796trrl c796trrr (by decide +kernel) c796trrl_closed c796trrr_closed
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762505898554) c796trl c796trr (by decide +kernel) c796trl_closed c796trr_closed
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23771539665) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 547901217
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf3e3008f0230fb003
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 1891901217
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f3403103c430dfcc3cf000c3c300cc3ff0
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c30f3c3c00cc033c08c3e3cfb303
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
