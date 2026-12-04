import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c582M : Machine 4 := unpackMachine4 4888647587
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333100cc433310f0c43031cc0c73c3133ff0c3fc03ff0c0fc000000fc0333f00031
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30038cc0e30fc80cf2333c8cff2003c8c33233cc8c0320fcc73f31330c8c0f2
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3cf3cc33f3cfccf3c33ccccf30f333f38ccce30f38c0ce33c3800ce0333b3033
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc33c3f0fcfc3f3ccf0cc3c3c0fcf03c300f0ffcf3ff3cc03f330f
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 4891847587
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf31cfff0003133ff333fc03ff03ffc30ff330fc00ff0c0fc000000fc00c3f033fc
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2003c83f32cfcc80cf203cc83332cccc803320c0cb303230cc8cf32
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3cc3ccf0f33c0cccfcecc0cc30f303f3b03ce30f38c0ce0033b00ce00f3b0fce
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f3f3fcfccf3c03cf30f3c0fcf0fc3cfff30c03c3ff33cfcc0ff3cffcf30cf
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 4895047587
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c8c33203cc4cffc000c4c03230ff00cfc333f000fc000000fc0303f00ffc
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccce30f38cf0e33038c30e30338c3f233fc80cf2003c8c0f2333c8c00e
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfcc0ff300fcf30f3cf3cc33f30fccc3333ccccc3c330c0cf3033cf0cf3f33
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3f30cf0fc3f3f0fcf33f3c0f0cc3f300fcffcc300f0f03f330f
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 4907847587
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6c9a0002a98077000058a01dd98a56280000045382936a0000e0aada800038200009114e080000002281000098e627007700098acab6a00262700000000100000198a44024da800989cb36a00262700004522281
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d9a04c655db2681319576d5a04c655cee5c731b27000e0009c5c003c522717000e04c72ecee580004835d9a04c6b99b538000483b36a0025b1a4d900096c6ab640025b1acd900096c672ec98e5b180004731483
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878645541542) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4c731cc4098e629001314880010000), (unpackWindows 14 3 5 0x1cbb59b5ab6b26d6cd955b2936403b9766b6ad6c9a772c0038000), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878645541542) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 4911047587
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f8c0fe30fc800f2033c8cff203cc4cffc000c4c0fc000000fc003ff0c032
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3c3f0f0c03f300fcc33c0ff30ffcc33f333ffb3033ccfcf3ff3
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 4920647587
noncomputable def c587tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1000c40f310c3c40ffc000000fc0303f0cffc
noncomputable def c587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2003c80cf230fcb3ff1ccfc40ff10ffc4c032
noncomputable def c587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c587tll c587tlr
noncomputable def c587trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f333ffb30330cfccc3fe300f8c0fe00ff80ffe
noncomputable def c587trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c3f0f0ffcf3ff30c03f30cf
noncomputable def c587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c587trl c587trr
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c587t⟩
theorem c587tll_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tll.values = true := by
  decide +kernel
theorem c587tlr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlr.values = true := by
  decide +kernel
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c587tll c587tlr (by decide +kernel) c587tll_closed c587tlr_closed
theorem c587trl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trl.values = true := by
  decide +kernel
theorem c587trr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trr.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c587trl c587trr (by decide +kernel) c587trl_closed c587trr_closed
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 4923847587
noncomputable def c588tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffc33ff3cffc0fff3c0fc000000fc0303f00ffc
noncomputable def c588tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c800f20c3c8c032ffff0003103cc7c032
noncomputable def c588tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c588tlll c588tllr
noncomputable def c588tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8f3f2fcfc833f2fc3c80cf230fcb33f2
noncomputable def c588tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8c03ef00f8fff2f3fc83ff2cffcbfff2
noncomputable def c588tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c588tlrl c588tlrr
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c588tll c588tlr
noncomputable def c588trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033c3ff8cffef3ffbc3fe00ffb03fe30ff80ffe
noncomputable def c588trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcc0ff3ccfccf3f3fcfcc3ff3
noncomputable def c588trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c588trll c588trlr
noncomputable def c588trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3ff0cf0cf3f30cf3c03ff00f0fc3cf0cf
noncomputable def c588trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fcf3ff3fcfcffcf3c0fcf33f3c3fcf
noncomputable def c588trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c588trrl c588trrr
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c588t⟩
theorem c588tlll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlll.values = true := by
  decide +kernel
theorem c588tllr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tllr.values = true := by
  decide +kernel
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c588tlll c588tllr (by decide +kernel) c588tlll_closed c588tllr_closed
theorem c588tlrl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlrl.values = true := by
  decide +kernel
theorem c588tlrr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlrr.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c588tlrl c588tlrr (by decide +kernel) c588tlrl_closed c588tlrr_closed
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trll.values = true := by
  decide +kernel
theorem c588trlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trlr.values = true := by
  decide +kernel
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c588trll c588trlr (by decide +kernel) c588trll_closed c588trlr_closed
theorem c588trrl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trrl.values = true := by
  decide +kernel
theorem c588trrr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trrr.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c588trrl c588trrr (by decide +kernel) c588trrl_closed c588trrr_closed
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 4927047587
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03e30fc8cff2003c80f31300c80cf233ff0c3fc03ff0c0fc000000fc000ff00031
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcc33f33cf0c03c3ff3cffcc3f0fccfcf30f30cfcf303330ff8cffe0c3cc0ff3
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 4930255227
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0c80cdc334031000000cc0c40f2
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 4930255347
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0c80cdc334031000000cc0c40f2
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 4930255427
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc0340310000c0000f3031
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 4933471207
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f0038cf2f3c8c3303cb0cdc0cb031000003103370f2
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 4949471207
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cd300c8c0cd030c43c3133334c300000c4cc0000000c00000c003031
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f3333cc0cf3c33cc3cf030e0033b000e30cc800f2c303b00ce
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 4981471207
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x876a22815d9760000991d94a4bcc3b5d583ba4bcc3b5d5874a4bcc3b5d58000000000228101dcb0660dd5874a4b0660dd58000ee00019848000000000010000000cc3b51005d9760001984894a4b0660dd58
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x4538200000ed44538292ecb00330ed994a52876ba92d0000700330eb95d9760000038201dd2876ba92d3ba52876ba92d74a52cc1ba92d000eecc1ba92d3ba52cc1ba92d94a52cc1ba92d74a52876ba92d
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022202255661) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3ba52cc3b55ea74a52cc3b55ea74a520660d5ea94976000195c201dd20660d5ea94a520660d5ea749760661daae949760661daae01dd200000ca6000eecc3b558a000000661da9eb2ed200000ca674976000195c2
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x94a4b0661db5792ecb00000b6794a4b00330b3701dcb0661db5774a4b0661db57000070000271700007876a2717b2ec7000004833b976003306f694976003306f601dcb000004833ba4b00330b37
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2614994264610282) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022202217866) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x661d00019cc3b5003300660d876a20000200000), (unpackWindows 15 4 5 0x5d976949767497694a5274a523ba5201dd2000ee92ecb94a4b74a4b3ba4b01dcb0000700000), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 3) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 3) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 3) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022202255661) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 3) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 3) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 3) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2614994264610282) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 3) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022202217866) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 4930295207
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c33230f34cfcd300c80c0d303343f00000003300000c4cccd
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f33003cb3033cf0cf30f3
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 4949503207
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3230cc8cfcd33334c3cd300c833310fcc40031000000300030c4c0cd
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0fcf3cf33f3cffcf3333cfccf3033003c80ccecf0cf30f3
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 4981503207
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc73c310ccc40c31cff0000310f0c733c000f0033c00f30000000c30330c0cf3003fc0
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c8cf32003c8cc3233f34c03230cc8cccd33c34c0cd30c343f31cfcc4030d03c34c3cd
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccccf3033cf0ccc3fe033f8ccfe33ff800fe30cf8cf3e300f8ccf230fc8cff2330f8c0fe
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f3ccfccf3f3f0fccc3c3f0fcc33f3c0fcc03c3c0fcffcf30f3cf3cf33f30c03c330f
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 4949511207
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc8cc320ff34c0320ccc8cccd0cf340031000000c0030334cfcd
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3cfcf3ff33ffccf0f33f3cf3c3303c3b3033cfccf33f3
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 4981511207
noncomputable def c600tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf033cc00cf000cc00000030c0cc3003cc0
noncomputable def c600tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303340f0d33c34030dcff00003100cc4c30d
noncomputable def c600tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16320) c600tlll c600tllr
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c80f32003c83332cf0c80332cccc80c3203f34c0320cf343ccdcf33403cdccf343c32
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc33333cccccffe333f8c3fecc0cccf3e30cf80f3e300f8ccf230fc8cff200cf8c0fe
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f3ccfccf3f3f0fccc3c3f0fcc33f300f0ffcc300f3f3cc30f33c3cc3cf30cfcc330f
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c600t⟩
theorem c600tlll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlll.values = true := by
  decide +kernel
theorem c600tllr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tllr.values = true := by
  decide +kernel
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16320) c600tlll c600tllr (by decide +kernel) c600tlll_closed c600tllr_closed
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 4933519207
noncomputable def c601tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd47400264740007e5f28162f4002647691d000991d3b31f97dd20000000228100000000400ecc00097483b30997dd200007e49281
noncomputable def c601tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18bd7e5f945a474997e51751d265f9450029f97e51400a265f94501d800264b4fd6265f92d3f59f97e4b58bd265f945
noncomputable def c601tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40237341) c601tlll c601tllr
noncomputable def c601tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d80001628000004538200012494e080004be5382000ff97e5d58bd0000382d475f97e514076012ebe101d92fbaf8751d0000382
noncomputable def c601tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa265f8ca62f4002632a91d00098cad4740026328fd6265f5ba000e975fac8003fdd7eb23f5800256e8fd67e5f5ba
noncomputable def c601tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31755021350) c601tlrl c601tlrr
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2825415686469) c601tll c601tlr
noncomputable def c601trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8e8e000120c0760132c7e01d92fcb1f97a3800048362f5f97e32a91d7e5f8caa474997e32b51d265f8ca0029f97e32b51d7e5f8ca
noncomputable def c601trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23a88000d2700012fca87fac58000d275ea2000349c003a65f61700012fc920c0038002617000ff92585c003fe5f617
noncomputable def c601trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088678019) c601trll c601trlr
noncomputable def c601trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5232fcbfad7a88132feb8ea204cbfafac5cbf2feb01fb2fb997fac58132feb01fb2fcbecc0004bf2fd301fa04b997c1488132feb
noncomputable def c601trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23a8cbf2d7feb172fcb5fc148cbf2d7f5ea32fcb5fd7a88132d7f8ea32fcbfafac58132d7f052204cb5fe3a88132d7f
noncomputable def c601trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1625858977771) c601trrl c601trrr
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940781491) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1700041980106) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3f2fa65f97e404ca5f7012efc9200240010000), (unpackWindows 13 3 5 0xfdd47548e98bd00148ea2bd441489fac01d9d62c0038000), c601t⟩
theorem c601tlll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlll.values = true := by
  decide +kernel
theorem c601tllr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tllr.values = true := by
  decide +kernel
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40237341) c601tlll c601tllr (by decide +kernel) c601tlll_closed c601tllr_closed
theorem c601tlrl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlrl.values = true := by
  decide +kernel
theorem c601tlrr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlrr.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31755021350) c601tlrl c601tlrr (by decide +kernel) c601tlrl_closed c601tlrr_closed
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2825415686469) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trll.values = true := by
  decide +kernel
theorem c601trlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trlr.values = true := by
  decide +kernel
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088678019) c601trll c601trlr (by decide +kernel) c601trll_closed c601trlr_closed
theorem c601trrl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trrl.values = true := by
  decide +kernel
theorem c601trrr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trrr.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1625858977771) c601trrl c601trrr (by decide +kernel) c601trrl_closed c601trrr_closed
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940781491) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1700041980106) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 4949519207
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd033c4000d3033400310000030000f00000f1
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e33cc800f200fc8cc3230f34cfcd300c8c332
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3300ccc3333ccccf303330c38cf0e000cf3c33
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 4965519207
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c00dccf033fc0000c73f00cc3033c00000033000ccc033cc0
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3230cc8c3cd33f34c032303340ccd30c34cf0d00334cccd
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3300ccc3033cc0cc3c33330f8c33e003c803f2300f8cf3e
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f3ff30c03c3c0fcc3cf3cf3ccccc3f33cfccf33f3
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 4981519207
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd033c4030d3033400310000030c00f30000f1
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e33cc800f200fc8cc3230f34cfcd300c8c332
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c604tll c604tlr
noncomputable def c604trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3300ccc3333ccccc0c3330cf8cf3ecc0cf3c33
noncomputable def c604trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trl.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trr.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 4930335327
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330330c03cc0fd300c800f2cc030003100000300030030003d
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 4930335527
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330330c03cc0fd300c800f2303f000310000033c0cc0f00f3d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 4936775207
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003100cc433c0ccf000031333003cc000000c0c0033033cc0
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3d33cf7033d30cf40f3dc0fc7003dcccc700f1c33c4033d
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0e30338cff230038c30e033c8ccf2300c800f2303c8c3f2
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccfccf3c3f0fcfc3f30cfcc03c330f3333b30330c03f330f
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 4939975207
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x99ea67400000022810001a988a0570c000999d62e004ced81cb80133b60000000004000004f53100000e04cf4e20b80133b60
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82e00003098077000058a01dd3d4d6298b80000c265c300000e080000045382a31699dbb04ee5a676ec15c1699dbb040004c45382
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943858605) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72e004cd7a994601335da751804cd76a14601335da62e13b768b9cb84edda2e75193b768ba1464edda2e01dd3b768ba0b84edda2e
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee5a67a84f000fa989c5e8c5800984f5c16002613cee580004833ba899d99d970a2676676860e000120c0038002717
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803043362422) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736860097070) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4cf499da7a981330013a9880010000), (unpackWindows 16 3 5 0x5c30b850eea519482e0e5c18b800ee8518ea319462e0b3b97462c0038000), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943858605) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803043362422) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736860097070) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 4943175207
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339600099d1000098da27407600098ad5e58002674400000022810000000040000046d1100000e04c6cc00005a22281
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72dc00028997960000a26ce580002898076000058a72dc0026744000004538200011114e0807646d158a
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698391169489) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb28000120d8b701315da3b16000120cec58133cba72f204cf2c979c8133cb2ce7204cf2c96e58133cba
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce72002593dcbc800964f5e72002593cec5a636747000e000985c003da226175b960025d1d8bc800964f
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1574642386051) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1699868785842) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x98da3688131001368880010000), (unpackWindows 13 3 5 0x67395e72e5e58bcb96e62dd9cb179600ec5b96762c0038000), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698391169489) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1574642386051) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1699868785842) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 4949575207
noncomputable def c610tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc003300ccc003c00000003000cc0033c00
noncomputable def c610tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf033cc00cf000cc00030030c0cc3003cc0
noncomputable def c610tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212736) c610tlll c610tllr
noncomputable def c610tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf40c3d330f4003dcff00003100cc4c03d
noncomputable def c610tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c8cffd300c8ccfd03cf4cf3d303f4c3fd
noncomputable def c610tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c610tlrl c610tlrr
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16320) c610tll c610tlr
noncomputable def c610trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038c3f233fc80cf233cc800f2303c8ccf2
noncomputable def c610trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cccfcecc0ccccce30c38cf0e30338c3ce
noncomputable def c610trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c610trll c610trlr
noncomputable def c610trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c300fcc03f33f3cfccf30f3cf3cf3ff3
noncomputable def c610trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0f0cc3f330f0fc3f30cf
noncomputable def c610trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c610trrl c610trrr
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c610t⟩
theorem c610tlll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlll.values = true := by
  decide +kernel
theorem c610tllr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tllr.values = true := by
  decide +kernel
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212736) c610tlll c610tllr (by decide +kernel) c610tlll_closed c610tllr_closed
theorem c610tlrl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlrl.values = true := by
  decide +kernel
theorem c610tlrr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlrr.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c610tlrl c610tlrr (by decide +kernel) c610tlrl_closed c610tlrr_closed
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16320) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trll.values = true := by
  decide +kernel
theorem c610trlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trlr.values = true := by
  decide +kernel
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c610trll c610trlr (by decide +kernel) c610trll_closed c610trlr_closed
theorem c610trrl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trrl.values = true := by
  decide +kernel
theorem c610trrr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trrr.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c610trrl c610trrr (by decide +kernel) c610trrl_closed c610trrr_closed
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 4952775207
noncomputable def c611tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc403310ccc43c310c0c73031cf0c73fc0ccf003fc0cf3000000033003cc00cf000031
noncomputable def c611tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c800f2303c8c332300c8cc3233cc8c3fd303f4ccfd03cf73f3100cf4c33d33cf4cffd
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c611tll c611tlr
noncomputable def c611trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfccf3c33ccccccfce33338c3cecc0ccc0ce33c3800ce33038c3f233fc8c00e30c380cce
noncomputable def c611trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcf33f33cfcfc3f330f0fc3f30cfcf03f300f0f03f3ff3cf3cf33f30c03c330f
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c611t⟩
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tll.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlr.values = true := by
  decide +kernel
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trl.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trr.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 4959175207
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cf4c33d03cf40f31000c4033100cf43fc00cf0333c0cf3000000033003cc000f033fc0
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff2333c8c3f2303c8cf32003c80cf2330c8cffd300c8ccfd303f40cfd30ff4c332
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33ccccc3f33cf0cf30330f0cc333333f38ccce30f38cf0e33038c30e303383033
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcf33f33cfcfc3f330f0fc3f30cfcf03f300f0f03f3ff3cf3cf33f30c03c330f
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 4965575207
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf003cc0cf30330c00000330000c3000cc0
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f40f3d33cf4033d000c40331300f4c33d
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf8c03e30cf8ccf2003c8c0f2033c8c3f2
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33f3f0fcc33f330f0c03f300f0cc3c3f0f
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
