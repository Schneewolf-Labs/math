import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c1125M : Machine 4 := unpackMachine4 2411913207
noncomputable def c1125tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc030303c0c00330000c000000c000f000300c0
noncomputable def c1125tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3013c0040301c0c043001f33000001c00073001
noncomputable def c1125tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c1125tlll c1125tllr
noncomputable def c1125tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc133307ccc10f3040cc10cc0733013cc070cc1
noncomputable def c1125tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccdc3334cccdf3337c0cd0033700cd303340ccd
noncomputable def c1125tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c1125tlrl c1125tlrr
noncomputable def c1125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c1125tll c1125tlr
noncomputable def c1125trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2303cbc0f20c3c800f2000c8c032f00cb00f2
noncomputable def c1125trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33e00cfb033e30cf83cf2c33c8ccf2f33cb3cf2
noncomputable def c1125trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1125trll c1125trlr
noncomputable def c1125trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0cccf33333ccccc333cc0cc0333c0ccfc333
noncomputable def c1125trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3c330fccc3cc30f3c03c030fc0c3fc30f
noncomputable def c1125trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1125trrl c1125trrr
noncomputable def c1125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1125trl c1125trr
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1125t⟩
theorem c1125tlll_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tlll.values = true := by
  decide +kernel
theorem c1125tllr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tllr.values = true := by
  decide +kernel
theorem c1125tll_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c1125tlll c1125tllr (by decide +kernel) c1125tlll_closed c1125tllr_closed
theorem c1125tlrl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tlrl.values = true := by
  decide +kernel
theorem c1125tlrr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tlrr.values = true := by
  decide +kernel
theorem c1125tlr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c1125tlrl c1125tlrr (by decide +kernel) c1125tlrl_closed c1125tlrr_closed
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c1125tll c1125tlr (by decide +kernel) c1125tll_closed c1125tlr_closed
theorem c1125trll_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trll.values = true := by
  decide +kernel
theorem c1125trlr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trlr.values = true := by
  decide +kernel
theorem c1125trl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1125trll c1125trlr (by decide +kernel) c1125trll_closed c1125trlr_closed
theorem c1125trrl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trrl.values = true := by
  decide +kernel
theorem c1125trrr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trrr.values = true := by
  decide +kernel
theorem c1125trr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1125trrl c1125trrr (by decide +kernel) c1125trrl_closed c1125trrr_closed
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1125trl c1125trr (by decide +kernel) c1125trl_closed c1125trr_closed
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 15211913207
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xee3480404b804e770000000088040001e4d201012ee5add2004b89cb7480000000040331d8000100012eb5add2099a8002770
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000048a0008e5bb97400209cee5d2662000b9b404c804ee550132b5ae51404cb96b9450132272e5140022d6ee5d
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536901925) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ddc6930132273a3c80448000383000003c9a4c04cad6e8f20008b7732d800239dccb60132001e32804cb96e8f2
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x209dcbe701320172b1c0022d72be70008e5caf9c99889cb5bb2662000367c998ad6b5bb2662e5ad6ec998804e5bb
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60671635) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537865398) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x39dc5bb803c84e7396e5adc01384e5b96b5ad6001c0010000), (unpackWindows 4 3 5 0x1324cc40020000), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536901925) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60671635) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537865398) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 1135113207
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf330cc83cd00c80c10000001033403e
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 2421513207
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33334c0cd033340cc10cc07330100337300100004300103300000030000c0c0333000301
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fccccc03330cccc300f0c0ccccf200cf8c0f2300c800f2033cb3033
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 15221513207
noncomputable def c1129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c00cc00f300003003c000000030003c000fc00
noncomputable def c1129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0d00034300d0303400c13f300000100c040cc1
noncomputable def c1129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c1129tll c1129tlr
noncomputable def c1129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e033c8003e030f80c32003340ccd000c800f2
noncomputable def c1129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0c0fc0c3f0f0fc33330c0cc3c3300ccc003f
noncomputable def c1129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1129trl c1129trr
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c1129t⟩
theorem c1129tll_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tll.values = true := by
  decide +kernel
theorem c1129tlr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tlr.values = true := by
  decide +kernel
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c1129tll c1129tlr (by decide +kernel) c1129tll_closed c1129tlr_closed
theorem c1129trl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129trl.values = true := by
  decide +kernel
theorem c1129trr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129trr.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1129trl c1129trr (by decide +kernel) c1129trl_closed c1129trr_closed
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 17781513207
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf23c3c8f032fc3340032fc0c80cc1003340001000000cc000c04f0cd
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f0c0fff03f0ccfc3033fc0cffcf2033c8fcf200cf80333
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 2427913207
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334cccd00337330103304c0cdcc00400010c004c0c000000c000333003301
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3f333300ccc3333cc03c033e0c0cc0cf2300c8c0f2333cb3033
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 15227913207
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3343cd30340c10034f0dff03f00f303c000000c003c00001
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcff33ccccf300fc03330cc03e0cc80f20cf8333
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 1141529287
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303330cc0fd00cb03e0004cc10000cc0303033d
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 3650329527
noncomputable def c1134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0fc030f03c00000c0033033c0
noncomputable def c1134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc070010c04ffc33f03fccff0001
noncomputable def c1134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1134tll c1134tlr
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333f3f2c3c83f230cc032c3f73fdccf403dc0f433d03f40f2
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1134t⟩
theorem c1134tll_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tll.values = true := by
  decide +kernel
theorem c1134tlr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tlr.values = true := by
  decide +kernel
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1134tll c1134tlr (by decide +kernel) c1134tll_closed c1134tlr_closed
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 16450329527
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c03f0fc0ff00c3cf3003c00003c0033033c0
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04001c007c01cff0ffc33f3cfc0ff3ffc
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdf3f4f3dfcf40fdf0f433d3c07f0130f733d
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3330fccffc3c83f200cb03203cb3f2
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 1109529567
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ffc0004f3c000030030f0cfc
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3ce00c83320338c33
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 8770329587
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ffc0004f3c000030030f0cfc
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300c833230cccf3
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 1109545587
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f040fd0ff433c000030000f0001
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf3303cccce3038f0e0338c33
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 1141545327
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff43cc00003000330001
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333ccffe30f8f3e33f8c33
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 8831145207
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80320cc80fd000030000043fd
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3333f8ffe30cccf3
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 2370369247
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c07000103c070f0130f00c00c0000003c0c0f000001
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33cc3f20c0cc30cf000c803f2cfc0400fdc03f703f2
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 2370369267
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf010fc07000103c070f0130f00c00c0000003c0c0f000001
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33cc3f20c0cc30cfc00c803f2003f700fd000cb03f2
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 2370369367
noncomputable def c1143tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc330cccf00fc0c0330c03303300000300003003c0
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd0cf733d03f4301cc07001cf300013004f01
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1143tll c1143tlr
noncomputable def c1143trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f23cc80f2c3c8c320cc8032cff4ffdc0cb332
noncomputable def c1143trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fff3303cf0f33cfcf3f0ccf33fcccff3
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1143t⟩
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tll.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tlr.values = true := by
  decide +kernel
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143trl.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143trr.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 2370369387
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0303c0cf00fc003030c00003000cc00cc0
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0c073013c07001c3333cc0004c01
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8332ccc80f2cff403203f70fd0ff7032
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cfc8c333cccff3
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 2370369447
noncomputable def c1145tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34d9013554023640002e934d90000ba4236404d550000056158100000000040000001358106cae04d60400003f15810
noncomputable def c1145tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11b58561a08d9560f560d365583d580046d60fc48d36558555008d93f15540d364fc55501ba6d60fc48
noncomputable def c1145tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 608096572736) c1145tlll c1145tllr
noncomputable def c1145tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20009ab500010ac080400062b020195c80026a740000002201011afc561a1ba6bf158686cae000080400026b0201
noncomputable def c1145tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd37507e2ad400241f8ab5237507e2ad48dd62b0ab523750ac2ad74dd42b0ab500098ac2ad74dd62b0ab5
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 606800565) c1145tlrl c1145tlrr
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1900210641000) c1145tll c1145tlr
noncomputable def c1145trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34d926b07dd011b8aab525ba6e2aad4923649ac1f74046c2aad496e9b07ab524046a6aad496e9a9aab525ba6c2aad49
noncomputable def c1145trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2374fc55aa88dd56156aad3755855aa88dd01356aa00080001a288dd560f6aad375583daab4dd01356aa
noncomputable def c1145trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2573222282114) c1145trll c1145trlr
noncomputable def c1145trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4680099576e9a9ac24fdba6c2b093f6e9b8ac24fee438000483000804d5b0800256156c20008fc55b080468000483
noncomputable def c1145trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6e9b07e255dba6e2b0957011b07e255dba6c2b0957011a9ac255dba6a6b0957011b0ac255c046e2b0957
noncomputable def c1145trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1900120414551) c1145trrl c1145trrr
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3632803174058) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18993818953) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20fc3f15ac2a04d715842b04d61583c0048000), (unpackWindows 10 3 5 0x34dd11ba6cafa6c88d9374d011b2b900020000), c1145t⟩
theorem c1145tlll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlll.values = true := by
  decide +kernel
theorem c1145tllr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tllr.values = true := by
  decide +kernel
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 608096572736) c1145tlll c1145tllr (by decide +kernel) c1145tlll_closed c1145tllr_closed
theorem c1145tlrl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlrl.values = true := by
  decide +kernel
theorem c1145tlrr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlrr.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 606800565) c1145tlrl c1145tlrr (by decide +kernel) c1145tlrl_closed c1145tlrr_closed
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1900210641000) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trll.values = true := by
  decide +kernel
theorem c1145trlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trlr.values = true := by
  decide +kernel
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2573222282114) c1145trll c1145trlr (by decide +kernel) c1145trll_closed c1145trlr_closed
theorem c1145trrl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trrl.values = true := by
  decide +kernel
theorem c1145trrr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trrr.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1900120414551) c1145trrl c1145trrr (by decide +kernel) c1145trrl_closed c1145trrr_closed
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3632803174058) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18993818953) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 2370369567
noncomputable def c1146tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xfc7ec000f94380022c01f2e9e4047fc3e5d9bacfc7fc3e5d9bac047ec000f94380117400000d9cff17400000d9ce2fec00000100000000000010022fec0000010000000000f9710000043e5d9bac
noncomputable def c1146tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8fe3f01f28e310008b01f2ecfd0117f00002e31ff17f00002e310023f01f28e310000400007cad22ffc00007cad00000000022010117f000f9770ff17f000f97700000001f2e201e2ffc00007cad
noncomputable def c1146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2531264778398180) c1146tll c1146tlr
noncomputable def c1146trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8b0001bfd28ff8b0001bfd2047f13e5d3fb2fc7f13e5d3fb200004000f95ba047fc000f95a2fc7fc000f95a2e2ffc0000058a000040000058a22ffc0000058a00000cbb37892000113e5d3fb2
noncomputable def c1146trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x117f0000066fff17f0000066ffc7f13e5d965f0008b00007a678ff8b00007a678fe3f01f2e64f000113e5d965f5ff8b000003838fe3fcbb378f20008b000003830023f01f2e64f047f13e5d965f
noncomputable def c1146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2473023731954) c1146trl c1146trr
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2532772311919869) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x3e5d9000f901f2e0000700000), (unpackWindows 15 4 5 0x8fe3f0023fff17f0117ffc7fc047fce2ffc22ffcfc7f1047f1000118ff8b0008b0000400000), c1146t⟩
theorem c1146tll_closed : every (GhostNGram.checkLocal c1146M c1146S 3) c1146tll.values = true := by
  decide +kernel
theorem c1146tlr_closed : every (GhostNGram.checkLocal c1146M c1146S 3) c1146tlr.values = true := by
  decide +kernel
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 3) c1146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2531264778398180) c1146tll c1146tlr (by decide +kernel) c1146tll_closed c1146tlr_closed
theorem c1146trl_closed : every (GhostNGram.checkLocal c1146M c1146S 3) c1146trl.values = true := by
  decide +kernel
theorem c1146trr_closed : every (GhostNGram.checkLocal c1146M c1146S 3) c1146trr.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 3) c1146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2473023731954) c1146trl c1146trr (by decide +kernel) c1146trl_closed c1146trr_closed
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 3) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2532772311919869) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 2370369587
noncomputable def c1147tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f03c0cf00fc003030c00003000cc00cc0
noncomputable def c1147tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0c073013c07001c3f33fc0004c01
noncomputable def c1147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1147tll c1147tlr
noncomputable def c1147trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8332ccc80f2cff403203f70fd0ff7032
noncomputable def c1147trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cfc8c333cccff3
noncomputable def c1147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1147trl c1147trr
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1147t⟩
theorem c1147tll_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tll.values = true := by
  decide +kernel
theorem c1147tlr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tlr.values = true := by
  decide +kernel
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1147tll c1147tlr (by decide +kernel) c1147tll_closed c1147tlr_closed
theorem c1147trl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147trl.values = true := by
  decide +kernel
theorem c1147trr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147trr.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1147trl c1147trr (by decide +kernel) c1147trl_closed c1147trr_closed
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 3653569207
noncomputable def c1148tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c00000403c00f3033cc0c0f000cc0c330030c00000000c0cc300ccc0
noncomputable def c1148tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c1333043f01c3c04cf01cfc043301ccc07030130004030130c040f01
noncomputable def c1148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c1148tll c1148tlr
noncomputable def c1148trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf2333c8c0f2003cb00f2033cb00fd000c8c33d00cf7033d003f70032
noncomputable def c1148trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccfcf33c30cf0cc3f330fcc33c30330c03f000ec0fc8c3f2c0c3b300f
noncomputable def c1148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1148trl c1148trr
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0x330ccc00), c1148t⟩
theorem c1148tll_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tll.values = true := by
  decide +kernel
theorem c1148tlr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tlr.values = true := by
  decide +kernel
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c1148tll c1148tlr (by decide +kernel) c1148tll_closed c1148tlr_closed
theorem c1148trl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trl.values = true := by
  decide +kernel
theorem c1148trr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trr.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1148trl c1148trr (by decide +kernel) c1148trl_closed c1148trr_closed
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 3656769207
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04fc0000700133003c000000c0c3033c0
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d0cf733d0f073c13c040c1c30403d
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc383f2cfc800e0cc80f20ff73fd00cb0f2
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30f38c333cccff3
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 3659969207
noncomputable def c1150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f73c1cc04f01c30703d
noncomputable def c1150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1150tll c1150tlr
noncomputable def c1150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0fcb3f200380f2cff40320ccb0f2
noncomputable def c1150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30f38c333cccff3
noncomputable def c1150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1150trl c1150trr
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1150t⟩
theorem c1150tll_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tll.values = true := by
  decide +kernel
theorem c1150tlr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tlr.values = true := by
  decide +kernel
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1150tll c1150tlr (by decide +kernel) c1150tll_closed c1150tlr_closed
theorem c1150trl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150trl.values = true := by
  decide +kernel
theorem c1150trr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150trr.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1150trl c1150trr (by decide +kernel) c1150trl_closed c1150trr_closed
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 3663169207
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0100070010c043c0cf030c000000c03300fc0
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff403203f70fd0ff703d0cf73c1c3043c100f733d
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1151tll c1151tlr
noncomputable def c1151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330f3803330cc00e0c383f203cb0f2cfc80ce
noncomputable def c1151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf0f033cccf003cc0f33cc3f33fcc30f
noncomputable def c1151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1151trl c1151trr
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151trl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trl.values = true := by
  decide +kernel
theorem c1151trr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trr.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1151trl c1151trr (by decide +kernel) c1151trl_closed c1151trr_closed
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 3669569207
noncomputable def c1152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc00004cc00f033c0cc000c000030000c030c0
noncomputable def c1152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d0cf733d3c070c13004301cc073c1
noncomputable def c1152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1152tll c1152tlr
noncomputable def c1152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200380f2c3c83f2c0c83320ff73fd00cb332
noncomputable def c1152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf303383ce30ccff3
noncomputable def c1152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1152trl c1152trr
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1152t⟩
theorem c1152tll_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tll.values = true := by
  decide +kernel
theorem c1152tlr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tlr.values = true := by
  decide +kernel
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1152tll c1152tlr (by decide +kernel) c1152tll_closed c1152tlr_closed
theorem c1152trl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152trl.values = true := by
  decide +kernel
theorem c1152trr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152trr.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1152trl c1152trr (by decide +kernel) c1152trl_closed c1152trr_closed
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 3672769207
noncomputable def c1153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f73c1cc04f01c30703d
noncomputable def c1153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1153tll c1153tlr
noncomputable def c1153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0fcb3f200380f2cff40320ccb0f2
noncomputable def c1153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30f38c333cccff3
noncomputable def c1153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1153trl c1153trr
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1153t⟩
theorem c1153tll_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tll.values = true := by
  decide +kernel
theorem c1153tlr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tlr.values = true := by
  decide +kernel
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1153tll c1153tlr (by decide +kernel) c1153tll_closed c1153tlr_closed
theorem c1153trl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trl.values = true := by
  decide +kernel
theorem c1153trr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trr.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1153trl c1153trr (by decide +kernel) c1153trl_closed c1153trr_closed
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 3675969207
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04fc0000700133003c000000c0c3033c0
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f703d3c070c1cf0433d
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1154tll c1154tlr
noncomputable def c1154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc383f2cfc800eccc80f200cb0320ccb0f2
noncomputable def c1154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30f38c333cccff3
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trl.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trr.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 3679169207
noncomputable def c1155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04fc0000700133003c000000c0c3033c0
noncomputable def c1155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fdcf0703d03070c1330433d
noncomputable def c1155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1155tll c1155tlr
noncomputable def c1155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f3b00e0c3b30e0fcb3f20cc80f2c3c800e
noncomputable def c1155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cff3303cf0fccccf33c0ccc330ccccf3
noncomputable def c1155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1155trl c1155trr
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1155t⟩
theorem c1155tll_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tll.values = true := by
  decide +kernel
theorem c1155tlr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tlr.values = true := by
  decide +kernel
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1155tll c1155tlr (by decide +kernel) c1155tll_closed c1155tlr_closed
theorem c1155trl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155trl.values = true := by
  decide +kernel
theorem c1155trr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155trr.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1155trl c1155trr (by decide +kernel) c1155trl_closed c1155trr_closed
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 3685569207
noncomputable def c1156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3c000f0303c00f3030cc0333033cc0cc300c0c00c30000c0000003000c03000cc0
noncomputable def c1156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30304ccc10fc070f0133c073f01ccc04c3010cc040301c0004c001c0c040f01
noncomputable def c1156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1156tll c1156tlr
noncomputable def c1156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cb0cf2c03cb0032003c8c0f2c03f4c33d003f4033dc00f4c03dc0cf40032
noncomputable def c1156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33f3ccf0c33c330fccc3f30cf0c03f033e0c0ccc3f200fcb03f2c00fb300f
noncomputable def c1156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1156trl c1156trr
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0x330ccc00), c1156t⟩
theorem c1156tll_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tll.values = true := by
  decide +kernel
theorem c1156tlr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tlr.values = true := by
  decide +kernel
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1156tll c1156tlr (by decide +kernel) c1156tll_closed c1156tlr_closed
theorem c1156trl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trl.values = true := by
  decide +kernel
theorem c1156trr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trr.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1156trl c1156trr (by decide +kernel) c1156trl_closed c1156trr_closed
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 3695169207
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f73c1cc04f01c30703d
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fcb3f200f80f2cff40320ccb0f2
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30ff8c333cccff3
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 3701569207
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f73c1cc04f01c30703d
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fcb3f200f80f2cff40320ccb0f2
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30ff8c333cccff3
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 3704769207
noncomputable def c1159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04fc0000700133003c000000c0c3033c0
noncomputable def c1159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f433dccf43c13c040c1c3073c1
noncomputable def c1159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1159tll c1159tlr
noncomputable def c1159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83f2cfc803e0cc80f20ff73fd00cb0f2
noncomputable def c1159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30ff8c333cccff3
noncomputable def c1159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1159trl c1159trr
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1159t⟩
theorem c1159tll_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tll.values = true := by
  decide +kernel
theorem c1159tlr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tlr.values = true := by
  decide +kernel
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1159tll c1159tlr (by decide +kernel) c1159tll_closed c1159tlr_closed
theorem c1159trl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159trl.values = true := by
  decide +kernel
theorem c1159trr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159trr.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1159trl c1159trr (by decide +kernel) c1159trl_closed c1159trr_closed
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 3707969207
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f73c1cc04f01c30703d
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fcb3f200f80f2cff40320ccb0f2
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30ff8c333cccff3
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 3711169207
noncomputable def c1161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04fc0000700133003c000000c0c3033c0
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd3f0703dc3043c1cf0433d
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1161tll c1161tlr
noncomputable def c1161trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecff833e03fb0fe0fcb3f20cc80f2c3c803e
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cff3303cf0f33cc3f33ccc0f3c3cf3f3
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1161t⟩
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tll.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161trl.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 4933569207
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c043f01300040f01c3c04c3c00000403c0000030000c0f030001
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33cc3f2300383033c00c803f2003f700fd000cb03f2
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 4936769207
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04fc0000700133003c000000c0c3033c0
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0fd0ff73fd0cf733d03043c100f40fd
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e033800ec03830ec3c83f20ccb33203cb3f2
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf30f3b3ce30ccff3
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 4939969207
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04fc0000700133003c000000c0c3033c0
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3fd00cb03203f70fd3c0433dccf43fd
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33830ecc380cecfc800e03cb0f20fcb00e
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cf38c333cccff3
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 4943169207
noncomputable def c1165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0103043010007001cc043c0cf030c000000c03300fc0
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333203cb032cff40320cc80fdc3f433d0f073c1ccf43fd
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1165tll c1165tlr
noncomputable def c1165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330ccf3cec3383ce00cc30ecc3800e0fcb3f2c0380ce
noncomputable def c1165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333c00f303c3f303cccf33fcc30f
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1165t⟩
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tll.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tlr.values = true := by
  decide +kernel
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165trl.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165trr.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 4949569207
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43c0cf00fc003030c00000c003c00cc0
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff733d03f70fd00f703d0c073013c0433d
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc383f2cfcb00eccc80f200cb0320ccb0f2
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cf38c333cccff3
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 4952769207
noncomputable def c1167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff433d0c073013c0733d
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1167tll c1167tlr
noncomputable def c1167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e0fcb3f2c0380f2c0c8332cccb0f2
noncomputable def c1167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cf38c333cccff3
noncomputable def c1167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1167trl c1167trr
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1167t⟩
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tll.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tlr.values = true := by
  decide +kernel
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167trl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167trl.values = true := by
  decide +kernel
theorem c1167trr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167trr.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1167trl c1167trr (by decide +kernel) c1167trl_closed c1167trr_closed
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 4959169207
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3f43fdcff733dcc04f010cf40fd
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cecfcb00ecc3b0f20ccb33203c83f2
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 4965569207
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf033cc000f0033c0cc3000cc00000330000c3003cc0
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8cf3d003f4c0fd00cf4c33d00c040f01300f40f3d
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccc03e30cf8cf3e333c803f2003c8c0f2033c8c3f2
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c30cfcc33c3ccfccc3c3f0f0c03f300f0cc3f3f0f
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 4968769207
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b97164ece16ea800020101173b46ce16e5ced1b380117164ece00004ed161001171b46ce16ea813161000000000400000013161000011b458416e5c6d1b38
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb732768ad22dc98b2755cb75a368ad0008c9da2b48b732768ad000800262b40025a368ad000098b08040005a2c201754800262748b75a368ad
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb746d15da22dd3b4576800246d15b200093b456c88b746d15da72dc0002a9800201315b275480000e08002000058a22dc0002a99cb701315b2
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16e5b2767475b9698b1d3c045da367475b9768d9d1c045b2767470116000120c045800974722dd164d769cb745935daa90e000120d6e58009747
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973351683546) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973309065685) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3276b46d164e768c6d1026298b00048000), (unpackWindows 8 3 5 0x5baae5b88b72dcb0116ea900020000), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973351683546) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973309065685) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 4975169207
noncomputable def c1171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3f43fdcff733dcc04f010cf40fd
noncomputable def c1171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1171tll c1171tlr
noncomputable def c1171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fecfcb03eccfb0f20ccb33203c83f2
noncomputable def c1171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c1171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1171trl c1171trr
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1171t⟩
theorem c1171tll_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tll.values = true := by
  decide +kernel
theorem c1171tlr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tlr.values = true := by
  decide +kernel
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1171tll c1171tlr (by decide +kernel) c1171tll_closed c1171tlr_closed
theorem c1171trl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171trl.values = true := by
  decide +kernel
theorem c1171trr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171trr.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1171trl c1171trr (by decide +kernel) c1171trl_closed c1171trr_closed
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 4981569207
noncomputable def c1172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3f43fdcff733dcc04f010cf40fd
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1172tll c1172tlr
noncomputable def c1172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fecfcb03eccfb0f20ccb33203c83f2
noncomputable def c1172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1172t⟩
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tll.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tlr.values = true := by
  decide +kernel
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trl.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trr.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 4984769207
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04fc0000700133003c000000c0c3033c0
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff433d3c04cc13f0733d
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e0fcb3f2c0f80f2c0c8332cccb0f2
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cff8c333cccff3
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 4991169207
noncomputable def c1174tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3f43fdcff733dcc04f010cf40fd
noncomputable def c1174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1174tll c1174tlr
noncomputable def c1174trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fecfcb03eccfb0f20ccb33203c83f2
noncomputable def c1174trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c1174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1174trl c1174trr
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1174t⟩
theorem c1174tll_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tll.values = true := by
  decide +kernel
theorem c1174tlr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tlr.values = true := by
  decide +kernel
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1174tll c1174tlr (by decide +kernel) c1174tll_closed c1174tlr_closed
theorem c1174trl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174trl.values = true := by
  decide +kernel
theorem c1174trr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174trr.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1174trl c1174trr (by decide +kernel) c1174trl_closed c1174trr_closed
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 6213569207
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc04c0c1c3c04cf010fc040001c000703c00000003c030f000f01
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33f00330c0ccc00fc0fc8c3f2c03f4003200fcb000e
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 6216769207
noncomputable def c1176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c1176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f20ccb3fd00c80f2c3f733d03f403dcf04fc10cf43fd
noncomputable def c1176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1176tll c1176tlr
noncomputable def c1176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f33ccc0f30ccf03330cf333cf3b0ce0f3b30ec03830e0338033
noncomputable def c1176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cf0f033cccf0c3f00f303cff30fcf3f3003f30f
noncomputable def c1176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1176trl c1176trr
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1176t⟩
theorem c1176tll_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tll.values = true := by
  decide +kernel
theorem c1176tlr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tlr.values = true := by
  decide +kernel
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1176tll c1176tlr (by decide +kernel) c1176tll_closed c1176tlr_closed
theorem c1176trl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176trl.values = true := by
  decide +kernel
theorem c1176trr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176trr.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1176trl c1176trr (by decide +kernel) c1176trl_closed c1176trr_closed
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 6219969207
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xe0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3cecf380ce0c3b30ec33b033
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 6229569207
noncomputable def c1178tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc03c000c0c30030000030003003300
noncomputable def c1178tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc07001cf00fc00004c01
noncomputable def c1178tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c1178tlll c1178tllr
noncomputable def c1178tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f73c1c304cc10f04fc1
noncomputable def c1178tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320ccb3fd03f70fd0ff4032
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1178tlrl c1178tlrr
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1178tll c1178tlr
noncomputable def c1178trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33830ecc3800ec3c83f2cfcb00e
noncomputable def c1178trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf0330f3b3ce00ccc33
noncomputable def c1178trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1178trll c1178trlr
noncomputable def c1178trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f3f3c3cccf30fccff3
noncomputable def c1178trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfcc3cf0f033cccf
noncomputable def c1178trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c1178trrl c1178trrr
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1178t⟩
theorem c1178tlll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlll.values = true := by
  decide +kernel
theorem c1178tllr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tllr.values = true := by
  decide +kernel
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c1178tlll c1178tllr (by decide +kernel) c1178tlll_closed c1178tllr_closed
theorem c1178tlrl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlrl.values = true := by
  decide +kernel
theorem c1178tlrr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlrr.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1178tlrl c1178tlrr (by decide +kernel) c1178tlrl_closed c1178tlrr_closed
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trll.values = true := by
  decide +kernel
theorem c1178trlr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trlr.values = true := by
  decide +kernel
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1178trll c1178trlr (by decide +kernel) c1178trll_closed c1178trlr_closed
theorem c1178trrl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trrl.values = true := by
  decide +kernel
theorem c1178trrr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trrr.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c1178trrl c1178trrr (by decide +kernel) c1178trrl_closed c1178trrr_closed
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 6232769207
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33040c1c30730130043013c04001cf00fc0330000003030c00f03001
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f20cc8032c0cb3320ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccf3303cc333c0ccc33cccf3cec3383cecc3800ec03830e0338033
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cf0f033cccf0c3f00f303cff30fcf3f3003f30f
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 6239169207
noncomputable def c1180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xe0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1180tll c1180tlr
noncomputable def c1180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3cecf380ce0c3b30ec33b033
noncomputable def c1180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1180t⟩
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tll.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tlr.values = true := by
  decide +kernel
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trl.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trr.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 6255169207
noncomputable def c1181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1181tll c1181tlr
noncomputable def c1181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c1181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1181t⟩
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tll.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tlr.values = true := by
  decide +kernel
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181trl.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181trr.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 6261569207
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1182tll c1182tlr
noncomputable def c1182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c1182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182trl.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182trr.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
