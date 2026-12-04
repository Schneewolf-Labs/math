import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c354M : Machine 4 := unpackMachine4 574631267
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc033c003f000f000000003000cc0003c00
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30034003100034300c3cc0030c0cc3003c0c
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209664) c354tll c354tlr
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c00f2000f80332330c83c3230cc83032000c8c03200c340c0d330343c0d30c340c32
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209664) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 638631267
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d0c0343c0ccc300300c000c4fc00ccc00f000000033000cf000f300
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030030c0003003c8003e0300ccc320f0c8c0320f034c30d0c0c8c332
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 766631267
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf800f3300c83032003c8003130034f0000000330000c030300d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 830631267
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf800f3300c83032003c8003130034f0000000330000c030300d
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 1086631267
noncomputable def c358tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00cf000fc000fc00f000000003000cc0003c00
noncomputable def c358tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30300c0f0303fc000f0333c003f033fc0
noncomputable def c358tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65280) c358tlll c358tllr
noncomputable def c358tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc73fcc000c40fcc00f30c3ccccf30cfcc
noncomputable def c358tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c343c0dcf0340c0d30034300dcc034cc0d
noncomputable def c358tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c358tlrl c358tlrr
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c358tll c358tlr
noncomputable def c358trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf32330c83c32cf0cb3032000c8c0320c0c80c32
noncomputable def c358trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f8cc3e003f8003e033c8c3f233fc8c03e
noncomputable def c358trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c358trll c358trlr
noncomputable def c358trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cccffe003cc0ffe00ffb03fe30ffb0ffe
noncomputable def c358trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f300fccc3f30cfcc0ff3
noncomputable def c358trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c358trrl c358trrr
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c358t⟩
theorem c358tlll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlll.values = true := by
  decide +kernel
theorem c358tllr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tllr.values = true := by
  decide +kernel
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65280) c358tlll c358tllr (by decide +kernel) c358tlll_closed c358tllr_closed
theorem c358tlrl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlrl.values = true := by
  decide +kernel
theorem c358tlrr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlrr.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c358tlrl c358tlrr (by decide +kernel) c358tlrl_closed c358tlrr_closed
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trll.values = true := by
  decide +kernel
theorem c358trlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trlr.values = true := by
  decide +kernel
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c358trll c358trlr (by decide +kernel) c358trll_closed c358trlr_closed
theorem c358trrl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trrl.values = true := by
  decide +kernel
theorem c358trrr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trrr.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c358trrl c358trrr (by decide +kernel) c358trrl_closed c358trrr_closed
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 1150631267
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff000cf00fc000fc033f003c0003c00000003000cc0033c00
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d0c034003100fc4000d0f03033cc0ff033fc00c0303fcc
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc320f0c8c0320c0c80c3233c340fcd330343c0d03c340032
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcccffe003cc33f3000f8c0fe33cc800f203fc8c3fe
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0x3300), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 1214631267
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032003c8300d000c4c00d300c830cc0cf30f0000000330000c0303fcc
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc30f333ff800f30cfcc03fe30ff8c03e03fc8003e303f80ffe
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 1278631267
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff3000f83032003c800f30c034003130034f0000000330000c030c032
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 69039267
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034c3100c7031f0c700c3030c0000030000033c0c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c003333bccec00fcf2033b0f2c0c80f233cb0ce
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 72239267
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03703230c7c310037c0c00c4c0000030003033031
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fcce000f003033b0cec3c8cf2f3c8cce
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 75439267
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c800d30c7c31c037c0c00c4c0000030003033031
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c003333bccec00f00e033bcf2c3c8cf2003b0ce
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 85039267
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0300031ccc0330c00c0333c0000c03300000000c00033000c300
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c3c0330cc800f200338c30d300c8c00d030c43c3133034cc32
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 88239267
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc43331000c43031cc0c7300c0cc33300000000c0000c033330c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f3003303380cce333380cf2333c800f230034c032303c800ce
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 91439267
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc430310c03030c0cc3003c0c30c033c0000c03300000000c000330033300
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c3c0300338c332003c83003330c8c30d300c8cc0d0f0c4c00d00c340332
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 94639267
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc7303100cc400310cc33330c0c0c4300c03300ccc000300000030003300030303300c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330300c0c33030c00c0cce3333b3003003380cf2333c800f230034c032303c8c0ce
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 101039267
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03703230c7c310037c0c00c4c0000030003033031
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fcfe000f00303fb0fec3c8cf2f3c8cfe
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 117039267
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c0cc300cf00ccc000f00cfc033c0000c03300000000c00033000c300
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c730310fc3330cc000c43c0ccf030300c0cf0333c0cc030330c
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 960) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33233cc8c03203c34cf0d330c8cc0d00c340f310f0c73c3130034c30d
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f3c030c00f30030300ccc3e003f8c3f2303c80cf2300f8c0fe
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 960) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 120239267
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc400310c0c403f10c03033cc00000c000cc0003fcc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc3fe03ff8cffe03fc800fe30034c032003c8c0fe
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 123439267
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00030003003c0c
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb03203c800dc0c4c31f0c700d
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfec0f80fec3f8ff2f3c83f2cfcbff2
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fffe0ffb3fe3ff8003
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 126639267
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3400cc000c43031cc000000c00000c0000c000300c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30000c30030030c003e000c8c032003c800fe
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 129839267
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370310037c0c0000c003030031
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fcf203cb0f233c8003
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 193839267
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0c400dc037c0c0000c003030031
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fcf203cb0f233c8003
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 257839267
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370310037c0c0000c003030031
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fcf203cb0f233c8003
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 385839267
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00cc032300340032003c8300c000c7300000000300000030000d
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 449839267
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc032003c80003000c4000d0000330000c030c00d
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 517039267
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003300c800f20003800310000330000c030c00d
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 520239267
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003300c800f20003800310000330000c030c00d
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 523439267
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c00f2000c8c0320003800310003730000000030000c030c00d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 526639267
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c00f2000c8c0320003800310003730000000030000c030c00d
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 533039267
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003300c800f20003800310000330000c030c00d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 536239267
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003300c800f20003800310000330000c030c00d
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 539439267
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c00f2000c8c0320003800310003730000000030000c030c00d
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 542639267
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c00f2000c8c0320003800310003730000000030000c030c00d
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 549039267
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c00f2000c8c032000f800310003730000000030000c030c00d
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 558639267
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003300c800f2000f800310000330000c030c00d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 565039267
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c0ccc0000c00c3003c00000003000cc0033c00
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30034033100034330ccc0303c0ccf0300031
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c8c332003c8c03200c34c30d000c8cc32
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00c0c030f00c3003000f8c03e0000f3003
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 568239267
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc43ff1003c430f10cfc433cc0ff30300c0000330000c3300031
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff8300300ff8c3fe03ff8003e300f803f2300c800f203fc8c0fe
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 571439267
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003300c800f2000f800310000330000c030c00d
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 574639267
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30034cc0d000c4300c0f030000d0c3033c00ccc0330000000030000f00330c0
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c030030c3003000f800030300c033230cc8c03230c340032330c800f2
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1857839267
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf300c800f20c00c00310000330000c030c00d
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 8257839267
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf300c800f20c00c00310000330000c030c00d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 9537839267
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf300c800f20c00c00310000330000c030c00d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 10817839267
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030003c00f2000c8c0320000c00310003730000000030000c030c00d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 21057839267
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33034033130034330c0f0333c0c000c4300c0c30330c0ccc000000cc0033c0000303300c
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03fcf00c003f0300c3003cc00c3c03033c800f2303c8cc3230c34c03230cc80003
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 23617839267
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f300c800f20c00c00310000330000c030c00d
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1985839267
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003c300d300c800f20c03000310000330003c000c00d
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 8385839267
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003c300d300c800f20c03000310000330003c000c00d
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 9665839267
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003c300d300c800f20c03000310000330003c000c00d
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 10945839267
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf000cc3033300c8300d000c800f200034300c000c730000000030003c000c00d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 21185839267
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30000300fc000cc0333003c0003c00000003000cc0033c00
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034003100cc4000d0f0333c0ccc300300ccc030330c
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8c30d300c8cc320f0373c0dcc0340c0d33034030d
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc3c33cf0cc003f0c0cf3033303c80cf2000cc0c33
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 23745839267
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033000fc300d300c800f20c03000310000330003c000c00d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 25025839267
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc003f300c800f20c0cc003130034f0000000330000c030300d
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 773039267
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d00cbc31c0c4c310034c0cf03000c0000c00c030031
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec338cf203cb0f2f3c8cce
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 776239267
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300dc0c8c31f0c400df0300310000c003033031
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cec3c8cf2f3c8cce
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 779439267
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203cb00df0c400d00c8031c0c4c0c0000c00f030c31
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec33800e33cbcf2c038cce
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 789039267
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0c0ccc00d300c800f200c3000310000330000c030f031
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 792239267
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc34c30d3ccc403310ccc4c00d000c4330cccc30300c000033000cc030f031
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf3c33cc0cf3cce0c0cc0c330333830cecc3380cf2003c8c0f2333c83cce
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 795439267
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc00c30330c00f3003300000033000cf0033300
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d3f0c433313ccc4f0310f03000310c0c43c31
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c411tll c411tlr
noncomputable def c411trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2330c8033230cc8c03233034030d30c340c32
noncomputable def c411trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc3cce0033830ce033380033
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411trl.values = true := by
  decide +kernel
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411trr.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 805039267
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300dc0c8c31f0c400df0300310000c003033031
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcfe00cf03303fb0fec3c8cf2f3c8cfe
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 821039267
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330c0c03033c0ccf03300c00f003cc0cf30030c0000033000cc300c3c0
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f313fcc40f310ccc4f3310fcc4c3cc000c73ccccfc3330cc00f30f031
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33e33cf8c3f2033c8ccf2300f8c032003c80f0d00c34c30d33c34c0f2
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33cf0cf3033cf3f83033030cf0cfe333fb30fec03f830fe033f83cfe
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 824239267
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff130034f0310cfc40ff10cf303fcc0000330000c0300031
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0ffe33ff83033303f830fe300c800f203fc8c3fe
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 827439267
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c0000c003030ccc
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3cb00d30c7c310037032
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c415tll c415tlr
noncomputable def c415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3fbff20fcb3f23fcb03e
noncomputable def c415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfffe0ffb3fe3ff8033
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415trl.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415trr.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 8513839267
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034300c000c4000d3c003f000000003000cc000000c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00330c0cc000f0c0c8f0323c0340032300c800f2
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 9793839267
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d000c4000d30037f0000000330003c000300c
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c30330003c00f2300c830323c0c80033
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 897839267
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370310037c0c0000c003030031
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfcf203cb0f233c8033
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 1029039267
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccc032003c8000e0033000310000330000c030c00d
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 1032239267
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccc032003c8000e0033000310000330000c030c00d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 1035439267
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x74886a33180085221a8cc6001c50869160b001d221a4582c02148869160b0000021a8cc602e45c0000208000076a33121400000269160718997000008080000000000800748b000002000001c00024851899700000820
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x142e400021a5d0189800086974001c6a331f510001da8cc3d2400216a330f4948b900008697400000000850100001a8cc1406148b0086a48c00085a8cc49f0748b0086a48c7142c021a923001d200009a2d
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7783045450848) c421tll c421tlr
noncomputable def c421trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x71460021a991806260000976a1d260021a9918001c6a33143e00060009a991a14980086a6460214886a32cc800008cc3dc1e0074886a32cc800008cc1470251898000869740000002147020074800002c28071421a8cb32
noncomputable def c421trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x214980086a39b71460021a8e6c00180086a39b8522c021a464dc50b008691931d260021a8e6c00008cc3dc860001c009a452d46260002176a50b9000085da926260002176a00002331f85c8748b00869193
noncomputable def c421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319837624735594) c421trl c421trr
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 323419627461213) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x86a300868009a6a3300008000080000), (unpackWindows 19 3 6 0x1462649898062650b9122e400084001c7146214981d260001801c50085200749c50b8522c748b0001c0000), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7783045450848) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421trl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421trl.values = true := by
  decide +kernel
theorem c421trr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421trr.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319837624735594) c421trl c421trr (by decide +kernel) c421trl_closed c421trr_closed
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 323419627461213) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1038639267
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1da29e20b0ed80acfa246b602b3e8900038a7882c000e000a0500000acfa1c00000000400f0480001004e9200004000780acfa24
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29e1744000000228101e0000ac9609d0002b250028014f1c0f0a0053c706b5a29e20b0f048002d4c6c12000b531b0a0053c70
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019663058988) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf3c2db0800a0056e3e3c28015b8f9b0a0056e3e00013c2ce08078000048a3b6029e1745ad80a785d100000114e0a09d000048a
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c120159fac14e00029db8538000a76cf0480567eb3b60014d389ad800534e23b5b3c2db09ad6cf0b6c201e0014d38800380567c3
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31892485826) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32223233489) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xa7800ac014c0010000), (unpackWindows 14 3 5 0x209d36143c280051ad81db001e0d6b4ed680ed6c1278240038000), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019663058988) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31892485826) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32223233489) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 1045039267
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccc032003c8000e0033000310000330000c030c00d
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 1048239267
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccc032003c8000e0033000310000330000c030c00d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1051439267
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc4330c00330c0cc00300300c000003000cc003300c
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033cc0cc000ec00380033003c8c0f2300340032300c80cf2
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1054639267
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c0c30330c00c0333300000033000cf00000c0
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33034033130034c0cccf030330c003300031
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c426tll c426tlr
noncomputable def c426trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000e303c80cf200038c33230c34c032330c800f2
noncomputable def c426trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0c330f0cc3033c30380033300cf3033
noncomputable def c426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c426trl c426trr
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426trl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426trl.values = true := by
  decide +kernel
theorem c426trr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426trr.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c426trl c426trr (by decide +kernel) c426trl_closed c426trr_closed
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 1061039267
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xd79700008a501d234a51c7910000751c44e4835e5d471128e0748d44e69e2400748a69160d0748d09471e440001dc44248500007000092140001da2424850000039a242000000000000800748d000002000000147110800000009a4581c
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d200009a3500001c4421404000071139a1d0000000021405262144a2946849885c44a51a000006890850149884228a51a006210000946849884008a51a0d79744a28a5035e5c228a2940d79728a28a5035e5dc44a2941262128a29468
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237043542297168) c427tll c427tlr
noncomputable def c427trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x180026a14600748e689342801d251c44d0a0000110851c080000002147020000090851c0801d200000d0a1d260a2947214001800251c851d26022947215235e44a29a5d48d78228a6975235e28a29a5d48d79c44a6974749844a51c85
noncomputable def c427trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d234a29a45ec748d44a6917b00748a51c458c00070026914b00000251c458c748d08a6917b48d7912945dc9235e08a5177248d78a2945dc9235e7113976a1d260a29a8518749844a6a14648d7800945dc8000044e68903
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128196328988998) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320361612876381) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0xa51c09471139a44a68a29a08a68009a44a50a29408a50009451c45c44e71129128a28a28228a00228e68971109a242000080000), (unpackWindows 7 3 6 0x1235e1d260001800748748d0001c0000), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237043542297168) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trl.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trr.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128196328988998) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320361612876381) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1070639267
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccc032003c8003e0033000310000330000c030c00d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 1077039267
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c0cf0333c0cf30330c00f30003c0303033f00003033c00000033000ccc0030c0
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc73331000c730cccf3300331003303f0ccfc30330c0f0333c0cccc30c0cc
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f2033c8ccf2003c8c33233cc8c0f2300c80f0d33c34030d30034cc0d30c34cc32
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf3c33cc0ccccfe0c0cc0c3333cf8cc3e30cf80c3ec00f8c03ec30f80cfe
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1080239267
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff10ffc430f1000c400f10cfc430cc0cf30300c000033000003303fcc
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff8303300ff8c3fe03ff8003e300f803f2300c800f203fc8c0fe
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 1083439267
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccc032003c8003e0033000310000330000c030c00d
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 1086639267
noncomputable def c432tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c00030330c000f033300000033000cf0033f00
noncomputable def c432tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c0f0333c0c0cc30300c03f003fc0cff03300c
noncomputable def c432tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c432tlll c432tllr
noncomputable def c432tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f30cfcccff30c3cc3033330cc00f3333cc
noncomputable def c432tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c8cf0d300c8c30d03cc4c00d330340f0d
noncomputable def c432tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c432tlrl c432tlrr
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c432tll c432tlr
noncomputable def c432trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e33fc8003ec00f80cf233cc800f2303c8c3f2
noncomputable def c432trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffe00ffb03fe30ffb00fec30f8cc3e003f8c0fe
noncomputable def c432trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c432trll c432trlr
noncomputable def c432trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cf0cc00f3303cc0c3333ff83033cc0cc3c33
noncomputable def c432trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f300fccc3f30cfcc0ff3
noncomputable def c432trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c432trrl c432trrr
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c432t⟩
theorem c432tlll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlll.values = true := by
  decide +kernel
theorem c432tllr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tllr.values = true := by
  decide +kernel
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c432tlll c432tllr (by decide +kernel) c432tlll_closed c432tllr_closed
theorem c432tlrl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlrl.values = true := by
  decide +kernel
theorem c432tlrr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlrr.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c432tlrl c432tlrr (by decide +kernel) c432tlrl_closed c432tlrr_closed
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trll.values = true := by
  decide +kernel
theorem c432trlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trlr.values = true := by
  decide +kernel
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c432trll c432trlr (by decide +kernel) c432trll_closed c432trlr_closed
theorem c432trrl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trrl.values = true := by
  decide +kernel
theorem c432trrr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trrr.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c432trrl c432trrr (by decide +kernel) c432trrl_closed c432trrr_closed
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 1096239267
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcdc33c4c00dc03c40031c00c40cf10f33030cccc330300c000033000cc0333ccc
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf3333cc0ccc30e0c0cc033330fc8c0f200fc8c03203334cccd003c8c00e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
