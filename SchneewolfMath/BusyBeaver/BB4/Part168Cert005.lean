import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c255M : Machine 4 := unpackMachine4 1159517297
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc4ccf130fc4c0f1300c400f1033c40f0ccfcc0c00c03cc000300ccc333300fcc0cf0c
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30308cffdcc0080ffdc0ff4c3fdc3ff4ccfd033f70cfdc03f4c33d33cf400fd303f403fd
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3b33ce03f3803cecc33b3cce30f383f0e0cc3b330e0c038cfc20ff0b3fc2cc03b3f0e
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff333fcc3ff303fcc33f3ccfcf0ff3c0fcf3cf300fcf30f3c00cc30f30f3ccc3f3
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 2503365297
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f1c3c4c0203303cc00c000cc033031
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3f3f303cf0f30fccff3
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 10183365297
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f13008f310cc733103c730c3c3300c00c000c0c33031
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0fcf3f33fcc03303cffc2f308fc2303b0f3
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 11463365297
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0b33c2cf00800f1cc0080f02330c4cf0c300c4c00c000c00c3033030cf31
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff303f3f0ff3c0fcc33f333fcf0f33303cf00330c0383c0ec30ccccf3
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 23047397337
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f30fcc000cf0c033000c303030c3330
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c733103c4f0cf03030ccc33f0c
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f020308ccdf3c40cdc337ccd
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfcf0ef308c0ef03bf0e
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 135437337
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030033730020c038c031000c030303003000f1
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 199437337
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334c0cd033c400f1303c4ccf1300303330cccc33030000c0303000cc0c031
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc0f330ecc038330e00c0c0cc23330800c233337300230308300e
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 391437337
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3133030c30c300c43c30000c03030030c0c00c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cc308300e0f03b3c02003c400cdcc00b3302
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 455437337
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4c30c300c40c31300300c0c000c030300f0c0cc0c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f30c20c0383c0ecf0083302003c400cdcc00b3302
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 519437337
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33130c30c031330c4c00c000c030300f0c0cc0c
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cc308300e0f03b3c020033730020300b3302
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 583437337
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4c33130030cc0c000c030300f0c0c30c
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030f03800030300f30c2cc00b3c02ccc08300e
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 711437337
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330c038033303f3400cd00f373002300c43ff03003030f0000c030300cfc000f1
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 839437337
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4030c30c30c0310f0c0c00c000c03030030c0cc0c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf30c20c0383c0ecf00b3302003c400cdcc00830c2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1031437337
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33030c30ccccc00cf0300333c3000cc33030000c030300f0c03330
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c00d303c40cf1333c4cc3130cc4cccc303300ccc300c400f1
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03b300eccc0b30c2cf308cccdcc008c0cd30c3400cd033373c02
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330f0cf3c3300ccc3cce0c0cf330ecf038330e0c33b3033
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 1095437337
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334c0f1033c4ccf130030c031000c03030cc0c000f1
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf330e00ccc33330c03b300e03334cccdcc008330e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1159437337
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30033030030cc0c030c03c30000c03030cc0c33c30
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334ccf100c37030d003c4c0f1300c4cc3130cc40cf1
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0380cc2cf308300e0030830c2cc00b3c02ccc0b30c2
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccccc3300ccc333303338cccecf038330eccc380c33
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1223437337
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0380333033cc00f100334c00c000c03030300c73002
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 20487477337
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f30fcc000cf0c033000c303030c3330
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc3330f0cf03030ccc33f0c
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd33f7cfd33c7cf1ccc40f1c3c40fd
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfcf0e3308c0ef03bf0e
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 71517337
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0f133330c0cc03330c031300303330cccc33030000c0303000cc000cc
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0f330ecc038330e00f0cccfdcc008c0fd333c400fd033f4300e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 135517337
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3003f730020c038c031000c030303003000f1
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 199517337
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c00ce0030c000e0c00b30020c038003d300c400f13003000300c0c0000c000c400fd
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 391517337
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc300f3030030cc0c030c03c30000c03030cc0c33c30
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc400f1303c40cf1330c4c33103c30cf0c300c4cf31
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b3f02cc30b33c2cc00b3c02330f400fd303f73302
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f30c300f0c33c30fc3b30ce0f03b3c0e0cc3830c3
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 455517337
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3103cc40f0c33c30c0310f0c0c00c000c03030030c0cc0c
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f33c20c0383c0ecf00b3f02003c400fdcc00833c2
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 519517337
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4cf0c300c4cc310f0c0c00c000c03030030c0cc0c
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ccf08300e0f0380f02003f73002cf00b3f02
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 583517337
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4cf3130030cc0c000c030300f0c0cf0c
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c00030300c0f03ccf08300ecc00b3c02cfc083c0e
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 711517337
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4030c30c3030cc0f0c0c00c000c03030030c0cc0c
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf30c20c0383c0ecc00b3c0230cc400f1003f73302
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1031517337
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cc03f300ff03003003cc03cc03f30000c03030cc0c33f30
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c03d33cf400fd30fc40ff1300c400f1033c4cff1
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3b30cecf33833cecc008300e333f4c3fd33ff43f0e
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcc33f3ccfcc3ff30f3cf3cf3cff3830f3cc3cc03f3
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1095517337
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd03fc400fd303f4c031000c030303003000f1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc33ce33ff730020c0383fce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1159517337
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4cf3133c30cc0c03c30c03103cc03c30cf0c33030000c03030030c0c00c
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffdc3ff703fd303f403fd30ff4cc3d003f4cff1033c4c3f1300f700fd
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce30f383f0e0c0383c0ecc3380fc20ff0b3f02cc00b3c02ccf0b3fc2
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcc0ff30cfcf33f333fcf30f300fcf3fce03f38cfce0c3ccc3f3
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 1223517337
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf30020c03803f3300c400f1000c030303003000fd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 199397357
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c0c4c31f0c4c0cf03000c00c3030c030031
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003f008c0ef03bc0d000b00df3c400d3034c02
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 391397357
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 519397357
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03800030000b30023c0083031003c4300c000c0c00c300c4000d
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 583397357
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1031397357
noncomputable def c289tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500d7ae8ce540026ba0b950017ae8ce54005eba000280cc8640000000060005500068140000663eb20b950009ae8
noncomputable def c289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c82f5ca9017204d72a4b9c8135ca9ce7204d72a73950000d250000000ca0400031f52810000664245400280d0ca9
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c289tll c289tlr
noncomputable def c289trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb9c80095562a8a0000c08002800050e0172001990b3950000d5dce720bd72a40029af5ca9015403334f4b950006d5d
noncomputable def c289trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x240331f0f2ad0000b9b2ab4001aecc05c80d7556000a663d558b9c8017556ce72005d55b2ad0000483
noncomputable def c289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546703500630) c289trl c289trr
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797927496873) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x35c00b998f019800240030000), (unpackWindows 8 3 5 0xce725ce405ce72a2e5402a80028000), c289t⟩
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tll.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlr.values = true := by
  decide +kernel
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289trl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trl.values = true := by
  decide +kernel
theorem c289trr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trr.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546703500630) c289trl c289trr (by decide +kernel) c289trl_closed c289trr_closed
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797927496873) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1223397357
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff3000ccf0020c03800f3000343031003c4300c000c0c00c300c73002
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 71437357
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 135437357
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc02003700d3008c0e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 199437357
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03800030000b30023c0083031003c4300c000c0c00c300c4000d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 263437357
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc02003700d3008c0e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 391437357
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 455437357
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc02003700d3008c0e
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 519437357
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03800030000b30023c0083031003c4300c000c0c00c300c4000d
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 583437357
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 711437357
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4300c300c430310cfc03ff0000c030300c3c0c00c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330c038003300ccf30020033403cd03f34f002
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 775437357
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e000cc000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 839437357
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cfc02003700d3008c0e
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 903437357
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033000ccf0020c0383033000343031003c4300c000c0c00c300c73002
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3300), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 1031437357
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c30cc0c0f030030c30030300c000c000f0000300c0c
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10f0c4033130cc40c31000c4c0310c0c4cc31
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc023c0083c02cf008300200034c00d330373002
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330f03830ce000cf30c2ccc08f3020c308300e
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 1095437357
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e000cc000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 1159437357
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30c000c73c0c330303c0c00c30300ccc030000c000c00330300300c0c
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x37000d003c4c0f1033c43c31cf0c40c310c0c73031330c4c331
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0800c23f0083302ccc08f0020f0083002030370c0dcc00b3c02
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf3033303380033300cf3c0e0cc3b300ecc308300e0f03800ce
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 1223437357
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff3000ccf0020c03800f3000343031003c4300c000c0c00c300c73002
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 71517357
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30fc0200f703d3008c0e
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 135517357
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30fc0200f703d3008c0e
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 199517357
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c4c0c00c000cc030031
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc330380c3c30c00ec0f4c02f00b00e
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 391517357
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0c00c300c0c330303c0c30030300c000c0033000033300c
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43c31cf0c4c331cc0c40c31000c4c0310c0c4cc31
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc083c02cf008fc020c00b3002033c4003d300f4f002
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c330e0030c30c3cc0383c0e3cc0b30c20c03b3c0e
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 455517357
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f13cc40f10cc703130c73313c3030ccc3300c00c000c3030031
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc33c3bcc230380c3fc0bc023c0b33dc0f433d3008cc2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 519517357
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c4c331300c43031330c4cc0c0f030c00c000c00c300c030c30c
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03800c33cc0b30c20c038fc0200c08f002000f73002cf00b3302
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 583517357
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1000f43c310c0c4cc3130cc43c0c30c30300c000c0c00c33030c031
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c00c30f03800030300cf302cc308fc023c00b3c02ccc08300e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 711517357
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e003cc003dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 839517357
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e003cc003dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 1031517357
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0c03f30cc0c0f0300f0c30030300c000c003f0000300c0c
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4cf31003c40ff1330c43c31300c43031030c40f31
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f023fc0b3c023f0083f02cc008f00230ff4cffd0c0083c02
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc3fce003cc33f30c0383c0eccf083fc2cff0833ce
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0x3300), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 1095517357
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff4c03d03fc4003d303f43031003c4300c000c0c00c300c403f1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff3003cc30f30cfcc30ce0cf38f00233ff730020c0383fce
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 1159517357
noncomputable def c318tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ccc0300c0c33030c00c000c00f3000030300c
noncomputable def c318tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c73031030c4c03103c30cf0c000c43031
noncomputable def c318tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c318tlll c318tllr
noncomputable def c318tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4cff1000f40cf1cf0c4cf31003c4c3f1
noncomputable def c318tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff4c3fd03ff403fd003f700fd303f703fd
noncomputable def c318tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c318tlrl c318tlrr
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c318tll c318tlr
noncomputable def c318trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc08fc020fc083c020c00b30023c00b3c02
noncomputable def c318trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38300e0f0383fc200f0b33c203f0b3fc2
noncomputable def c318trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c318trll c318trlr
noncomputable def c318trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf3fce003cc0fce00f38c3ceccf38cfce
noncomputable def c318trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f300fccc3f30cfcc0ff3
noncomputable def c318trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c318trrl c318trrr
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c318t⟩
theorem c318tlll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlll.values = true := by
  decide +kernel
theorem c318tllr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tllr.values = true := by
  decide +kernel
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c318tlll c318tllr (by decide +kernel) c318tlll_closed c318tllr_closed
theorem c318tlrl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlrl.values = true := by
  decide +kernel
theorem c318tlrr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlrr.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c318tlrl c318tlrr (by decide +kernel) c318tlrl_closed c318tlrr_closed
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trll.values = true := by
  decide +kernel
theorem c318trlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trlr.values = true := by
  decide +kernel
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c318trll c318trlr (by decide +kernel) c318trll_closed c318trlr_closed
theorem c318trrl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trrl.values = true := by
  decide +kernel
theorem c318trrr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trrr.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c318trrl c318trrr (by decide +kernel) c318trrl_closed c318trrr_closed
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 1223517357
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc300ecc008f002003cc3031003c4300c000c0c00c300c4003d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 7365377
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e000083002cc008c031000c0000c3003000f1
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 71365397
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f003300fc0e3008c0e000ccf103c70f1c030030c0c000cc0c7cf1
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 135365397
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033008c0e000f03103c700c00c000c00c70f1
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 199373397
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40cd03c70f133c400cc030c3000c3030f0c3031
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fc0e000f003c008c023337ccd0008c0e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 199381397
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf100370f1c0c40f133c400cc030c3000c3030f0c0031
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c003303bc0ec00c002c008ccd03370cdf334c02
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 199389397
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf103370f1c0c40f133c400cc030c3000c3030f0c0031
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c003303bc0ec00cc0200380023337ccdc00b00e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 199413397
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c43330cccc33030000c0303000cc0c00c
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003cc00f300e0cc3b330e3000b3002303340ccd33334300e
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 199421397
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c400cd00cc4c031330c4c33100c30c00c330300c30000c030300f0c0c30c
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc030f00c3c0ecc308300e0c00cc302ccc0b3c02cc008cc0200c0830c2
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 199429397
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c400cd300c4cc3130cc4c00c330300c30000c030300f0c0c30c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030f00f30c20c0383c0e00c08c302cc008cc02cf00b3302
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 199437397
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd033c400f1303c4ccf1300303330cccc33030000c0303000cc0c031
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330300c0c33030c00c330eccc3b30030c0380cc23330800c23000b30023030b300e
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 199469397
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40fd03c70f133c400cc030c3000c3030f0c3031
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fc0e000f003c008c0233f7cfd0008c0e
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 199493397
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4c00c300c400f10cfc00ff0000c0303000fc03ff0
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c300e0cf383fce33ff4c002303f4c3fd03ff73002
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 199501397
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c03303103c7c3000c303030c000c
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4ff1f3c43f1cfc7ff1
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e000b0023008ffdf3f43fdcff7ffd
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300ffce333bcce3f38003
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 199509397
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c33c30030c30030cc0c30c303c30cf0c33030000c03030030c00f30
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4c002300f4cc3d003f4c0f1033c4cf31330c4c331003c4c3f1
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0833c2cfc0830c2cc30b330203c0803023300b3c0230c08cf02
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f3c030c00f30030300c330e0fc383c0e0c03b300ecf03b30ce
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 199517397
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x800f1000f400fd300300031000c0303000030c031
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30000c30030030c300e0c00b30020003800ce
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 263365397
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300cc023038003c0c40f100c000cc0330f1
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 391365397
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cc008300e0000cc031000c0000c3003000f1
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 455373397
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0c00c300c4000d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 455381397
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4000d
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 455389397
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030000b30020c03800f1000c0c00c300c4000d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 455397397
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4000d
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 455413397
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0c00c300c4000d
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 455421397
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4000d
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 455429397
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030000b30020c03800f1000c0c00c300c4000d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 455437397
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4000d
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 455469397
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4003d
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 455477397
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0c00c300c4003d
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 455493397
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4003d300c400f100fc40ff00ffc030f0000c000f00cfc0c00c
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce0c00c300e0c33833ce03ff4cffd303f403fd30ff73002
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 455501397
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0c00c300c4003d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 455509397
noncomputable def c349tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4030c30c30c00c000c0033000030cc0c
noncomputable def c349tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008003d300f4c0f1330c4c331003c40cf1
noncomputable def c349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c349tll c349tlr
noncomputable def c349trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b30c20c03800c20f00b3c02ccc0830c2
noncomputable def c349trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00c0c030f00c3003cf038330e0000f3003
noncomputable def c349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c349trl c349trr
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c349t⟩
theorem c349tll_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tll.values = true := by
  decide +kernel
theorem c349tlr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tlr.values = true := by
  decide +kernel
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c349tll c349tlr (by decide +kernel) c349tll_closed c349tlr_closed
theorem c349trl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349trl.values = true := by
  decide +kernel
theorem c349trr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349trr.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c349trl c349trr (by decide +kernel) c349trl_closed c349trr_closed
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 455517397
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1000f40331300c4cc3130cc4030c30c30c00c000c0000c330300031
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c030030c30030f03800030300c30c2cc30b3c02cc0083c02ccc08300e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 519365397
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c000e0c00b30020c038c031003c4c00c000c0000c000c40002
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 4423365397
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc008300e0c00c00f1000c0c00c300c40002
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 8263365397
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c300e0c00c00f1000c0c00c300c73002
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 9543365397
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003c003300bc02303b003
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 10823365397
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc008300e0c00c00f1000c0c00c300c40002
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 22343365397
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc300e0c00c00f1000c0c00c300c73002
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 23623365397
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33302cc00b3c02303c4c331003c40cf1300c4030c30c30c00c000c0033033030cc31
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03fcf00c003f0300c3003cc00c3c030cc383c0ecf038300e0c30b30c2cc0380003
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 711373397
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0ccc02c334ccd303b0f1c0c40f1003003030c3c30c0300cd
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 711381397
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c400c00c0c30f0c300c
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038033c0ccccdc0340cdc334c02
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 711389397
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c400c00c0c30f0c300c
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038033c0cc00ec334ccd300b00e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 711413397
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c430cd303c4c031003c40cf100c30f330300300330000c0f0300ccc0c30c
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33cf0cf3033ccc383033030cc300ecc03b3ccd033343ccdcc008330e
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
