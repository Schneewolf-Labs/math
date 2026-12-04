import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c704M : Machine 4 := unpackMachine4 5827107297
noncomputable def c704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32cf34332cccb0cd03070c103343cd
noncomputable def c704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c704tll c704tlr
noncomputable def c704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccf3f3cc3f3cccc0f300cf0330ccf0f3
noncomputable def c704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf333fccf0f3c0cfc03c30fcc3f0cf
noncomputable def c704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c704trl c704trr
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704tll_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tll.values = true := by
  decide +kernel
theorem c704tlr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tlr.values = true := by
  decide +kernel
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c704tll c704tlr (by decide +kernel) c704tll_closed c704tlr_closed
theorem c704trl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704trl.values = true := by
  decide +kernel
theorem c704trr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704trr.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c704trl c704trr (by decide +kernel) c704trl_closed c704trr_closed
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 8387107297
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc130334330cccc3000c10ccc33330000c3303000cc3300c
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c0cf3333cc0ccfcccc8c0333333403320ccc8c0f3
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 10947107297
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333cccf30333cc0f3cccc8c033033cc033200304c0cd0cc300030cc0c3300cccc303332
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 14787107297
noncomputable def c707tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf030cf000c0c303cc0ff0
noncomputable def c707tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f370c13330fcc03040cd
noncomputable def c707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c707tll c707tlr
noncomputable def c707trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3cf033ccc8f32fccb333
noncomputable def c707trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffccfff3fc0ffcfcf03fccff0ff
noncomputable def c707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c707trl c707trr
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707tll_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tll.values = true := by
  decide +kernel
theorem c707tlr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tlr.values = true := by
  decide +kernel
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c707tll c707tlr (by decide +kernel) c707tll_closed c707tlr_closed
theorem c707trl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707trl.values = true := by
  decide +kernel
theorem c707trr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707trr.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c707trl c707trr (by decide +kernel) c707trl_closed c707trr_closed
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 18627107297
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c033fccc8c033cccc803320ccc8f33230334330c00307300c000c33030fc033c0cd
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff0f3fcccfff33ff3cfffccff333f3ccfc0cf33c3cff0f30ccfc0cff
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 21187107297
noncomputable def c709tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc003f00cfc333f0cc3c03cf0000c330300c3c33cf0
noncomputable def c709tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc13033733cccff3000c1cfc3330cc0cc33330c0fc333ccc
noncomputable def c709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c709tll c709tlr
noncomputable def c709trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033303cc0f320fccb3f3200cc8333230f340fcd33f373332
noncomputable def c709trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc0ff033fcccff300fcc33f333ccc3f333fcccf3f
noncomputable def c709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c709trl c709trr
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c709t⟩
theorem c709tll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tll.values = true := by
  decide +kernel
theorem c709tlr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlr.values = true := by
  decide +kernel
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c709tll c709tlr (by decide +kernel) c709tll_closed c709tlr_closed
theorem c709trl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trl.values = true := by
  decide +kernel
theorem c709trr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trr.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c709trl c709trr (by decide +kernel) c709trl_closed c709trr_closed
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 23747107297
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc833f20ccc8c0cd00ccb33320ff33330c0cf33300c000c330300cc3000c1
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fcc0ff033fcc3ff333ccc0f3033cf3ff203fc83ff2300cc0ff3
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 25027107297
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc83cdcf34332c3040cd3f33fcc03070cd
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcf30fcf3f303cf0f3fccb033cccccf3
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0ff33f03ffcff
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 1987115297
noncomputable def c712tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48064b1c9a980001431369800050cfda600014318a60000180000000006018a480001809a9200006018a6000050c
noncomputable def c712tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6298000d5518afd6bcb3c9abf5af2cf26ad56bcb3c9abe01f2cf000d56bcb3c62b55af2cf000fd6bcb3c
noncomputable def c712tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1696378374972) c712tllll c712tlllr
noncomputable def c712tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfda63ad55526a60eb5554d5a63ad5553f698075554629801d55526a60075554d5a601d55518a60eb5554
noncomputable def c712tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfdb401d6b8136d0075ae0d5b401d6b814c88003ae09a995ad5553569d6b5554fda75ad5552d388003ae0
noncomputable def c712tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693918647636) c712tllrl c712tllrr
noncomputable def c712tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655900415316) c712tlll c712tllr
noncomputable def c712tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9abe3ad6b83f6d0eb5ae062be3ad6b8136d0eb5ae09abe01d6b814c88eb5ae0b4e23ad6b8356d0eb5ae0
noncomputable def c712tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5314000f0966afd6b5ae00000000c807f6d56b5ae0b4e35ad6b8136d56b5ae0d5b55ad6b818afd6b5ae0
noncomputable def c712tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428301765344) c712tlrll c712tlrlr
noncomputable def c712tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a995ad7117f698075c4562995ad71153698075c455314000f8c58a60075c459a9801d71175698075c45
noncomputable def c712tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26d5ad79a41fb0eb5e6957ec3ad79a41ab0eb5e69d5a75ad7117f69d6b5c45026c3ad79a55ab0eb5e69
noncomputable def c712tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334080920645) c712tlrrl c712tlrrr
noncomputable def c712tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3106603547685) c712tlrl c712tlrr
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1696378346208) c712tll c712tlr
noncomputable def c712trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18a6007c7aa53155ad71f6d3556b5c7d00000190e094c50eb5c7d56ad5ad79a41fb56b5e6957ed5ad79a6d350eb5c7d
noncomputable def c712trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5314000120d8afd6bc7da9abf5af1f6a6ad56bc7da00135af1f6800d56bc7da62b55af1f6800fd6bc7da
noncomputable def c712trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655900911530) c712trlll c712trllr
noncomputable def c712trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd5a601e22ae6a600788ab4da601e22ac000578fd270000321d20d4c5000060f026c000e64d8a600788ab
noncomputable def c712trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x53143ae3ecd4c50f8ffb3b4d43e3fecf569d6b88ab62995ae22ae6a656b88ab4da75ae22aff69d6b88ab
noncomputable def c712trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4357647468715) c712trlrl c712trlrr
noncomputable def c712trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3106603533443) c712trll c712trlr
noncomputable def c712trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26d5ae353c1fb0eb8d4f57ec3ae353c1ab0eb8d4f53155ae3eced3556b8fb3026c3ae353d5ab0eb8d4f
noncomputable def c712trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x53143ad595d4c50075657b4d401d595d4c5000365756ad5ae353c1fb56b8d4f57ed5ae353ed350003657
noncomputable def c712trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114712874319) c712trrll c712trrlr
noncomputable def c712trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56ac3ad67cd5fb00039f306ac3ad67cd4c5578ffeb53155ad595ed3556b565700015e3ffaed35578ffeb
noncomputable def c712trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb4d55e3f5fc000578fd7f53155e3f5fc1fb56b59f357ec3ad67cc1ab56b59f356ad5ad67cd5fb56b59f3
noncomputable def c712trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 136112200179) c712trrrl c712trrrr
noncomputable def c712trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3106618955351) c712trrl c712trrr
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3106618970035) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114712862313) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xad7801f2b5a8eb500ea01900018000), (unpackWindows 20 3 5 0x9abec57c00fcd5a62b400695fb03f656ac0d5809b7ed3d5a69b4e6a6314cb4d4a6280048000), c712t⟩
theorem c712tllll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tllll.values = true := by
  decide +kernel
theorem c712tlllr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlllr.values = true := by
  decide +kernel
theorem c712tlll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1696378374972) c712tllll c712tlllr (by decide +kernel) c712tllll_closed c712tlllr_closed
theorem c712tllrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tllrl.values = true := by
  decide +kernel
theorem c712tllrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tllrr.values = true := by
  decide +kernel
theorem c712tllr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693918647636) c712tllrl c712tllrr (by decide +kernel) c712tllrl_closed c712tllrr_closed
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655900415316) c712tlll c712tllr (by decide +kernel) c712tlll_closed c712tllr_closed
theorem c712tlrll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrll.values = true := by
  decide +kernel
theorem c712tlrlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrlr.values = true := by
  decide +kernel
theorem c712tlrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428301765344) c712tlrll c712tlrlr (by decide +kernel) c712tlrll_closed c712tlrlr_closed
theorem c712tlrrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrrl.values = true := by
  decide +kernel
theorem c712tlrrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrrr.values = true := by
  decide +kernel
theorem c712tlrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334080920645) c712tlrrl c712tlrrr (by decide +kernel) c712tlrrl_closed c712tlrrr_closed
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3106603547685) c712tlrl c712tlrr (by decide +kernel) c712tlrl_closed c712tlrr_closed
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1696378346208) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trlll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trlll.values = true := by
  decide +kernel
theorem c712trllr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trllr.values = true := by
  decide +kernel
theorem c712trll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655900911530) c712trlll c712trllr (by decide +kernel) c712trlll_closed c712trllr_closed
theorem c712trlrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trlrl.values = true := by
  decide +kernel
theorem c712trlrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trlrr.values = true := by
  decide +kernel
theorem c712trlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4357647468715) c712trlrl c712trlrr (by decide +kernel) c712trlrl_closed c712trlrr_closed
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3106603533443) c712trll c712trlr (by decide +kernel) c712trll_closed c712trlr_closed
theorem c712trrll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrll.values = true := by
  decide +kernel
theorem c712trrlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrlr.values = true := by
  decide +kernel
theorem c712trrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114712874319) c712trrll c712trrlr (by decide +kernel) c712trrll_closed c712trrlr_closed
theorem c712trrrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrrl.values = true := by
  decide +kernel
theorem c712trrrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrrr.values = true := by
  decide +kernel
theorem c712trrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 136112200179) c712trrrl c712trrrr (by decide +kernel) c712trrrl_closed c712trrrr_closed
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3106618955351) c712trrl c712trrr (by decide +kernel) c712trrl_closed c712trrr_closed
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3106618970035) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114712862313) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 8387115297
noncomputable def c713tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc33c300ccc00c30000c03030cc0c03c30
noncomputable def c713tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc33cf03f3c0f0f0cfcc030f0cc3c03cf0
noncomputable def c713tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c713tlll c713tllr
noncomputable def c713tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc333c0c0cc30fff03cfc03ff0cffc3300c
noncomputable def c713tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400c10033733cccfc3330cccf3333fcc
noncomputable def c713tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c713tlrl c713tlrr
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c713tll c713tlr
noncomputable def c713trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff340fcd33f3433cd3333403cd30f3733cd
noncomputable def c713trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3333ccccc033300cc8c033330ccc333
noncomputable def c713trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c713trll c713trlr
noncomputable def c713trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3ccccf30f3ccf0f30c3c0f0f3033cc00f30fcccff3033cc3f33cfcccc0f3333cccc0f
noncomputable def c713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c713trl c713trr
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c713t⟩
theorem c713tlll_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tlll.values = true := by
  decide +kernel
theorem c713tllr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tllr.values = true := by
  decide +kernel
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c713tlll c713tllr (by decide +kernel) c713tlll_closed c713tllr_closed
theorem c713tlrl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tlrl.values = true := by
  decide +kernel
theorem c713tlrr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tlrr.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c713tlrl c713tlrr (by decide +kernel) c713tlrl_closed c713tlrr_closed
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713trll_closed : every (GhostNGram.checkLocal c713M c713S 2) c713trll.values = true := by
  decide +kernel
theorem c713trlr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713trlr.values = true := by
  decide +kernel
theorem c713trl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c713trll c713trlr (by decide +kernel) c713trll_closed c713trlr_closed
theorem c713trr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713trr.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c713trl c713trr (by decide +kernel) c713trl_closed c713trr_closed
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 10947115297
noncomputable def c714tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c330f03c3c33330000c33030cf0c33f30
noncomputable def c714tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf033300c0f030fff0ccfc0f3f0cffc0300c
noncomputable def c714tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c714tlll c714tllr
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff34cfcd0ff3433cd33334c3cdccf3400c1ccf333fcccc333330c0fc333f0ccf330c0cd
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c714tll c714tlr
noncomputable def c714trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc83332ccccb3c32cc0c80c320f0c80332
noncomputable def c714trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccccf330fccc3333300cccc3330ccf3333
noncomputable def c714trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c714trll c714trlr
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3ccccf30f3cc0cf33c3c00cf0333cc30f3003ccc0f30fccc0f3033ccccf333fcc0f0f
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c714t⟩
theorem c714tlll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlll.values = true := by
  decide +kernel
theorem c714tllr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tllr.values = true := by
  decide +kernel
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c714tlll c714tllr (by decide +kernel) c714tlll_closed c714tllr_closed
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trll.values = true := by
  decide +kernel
theorem c714trlr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trlr.values = true := by
  decide +kernel
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c714trll c714trlr (by decide +kernel) c714trll_closed c714trlr_closed
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 21187115297
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc33ff0ccfc0fcf00cfc0f3f00f3c0f0f0033c030f0000c33030cc3c33cf0
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd00f3400c1ccf333fcc00f073f0ccc333330ccc030330c0fc333ccc
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf330fccc333303cc8c033ccccc3fcdcff340fcd0cf3733cd33f340332
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff03cfccf3f333fccff3300fcccf3303cc0cf330fccc33f
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 23747115297
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccccf33030cc0fc333f0ccc333300c0cc30f0f0000c330303f3c3330c
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c83cf200cc830f2cc3c8c0cd0cf373fccccf303fcc0030733cd
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cc03f3cccccc0f3033cf3ff2300cc0ff20cfcb33f20ffc83333
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff333fc03ff30ffc0f3f33cfcc03f03fcccff330cfcc0ff
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 707131297
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc0332300ccc0f30cc3000c1000c33030cc030c0fd
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 716739297
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f400c1cc0f4c0fd3c030330c000c33030cc030f001
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3303cc30f3cc3ccc03300cc8300ecc03bc033
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 719939297
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc0cf3cc03803320c038c033cc0f4f00100307300c000c330300cc30c0fd
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 726339297
noncomputable def c720tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc33c00ccc030330c00033000c000c03030cc0c0c00c
noncomputable def c720tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdcc0f400fdc03f700c1fcc30f00100304303d
noncomputable def c720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c720tll c720tlr
noncomputable def c720trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033cc0380033c00cfc33200ccb033230cc8300e
noncomputable def c720trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccccf3f03cc0cf3c33cfccf3
noncomputable def c720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c720trl c720trr
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c720t⟩
theorem c720tll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tll.values = true := by
  decide +kernel
theorem c720tlr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlr.values = true := by
  decide +kernel
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c720tll c720tlr (by decide +kernel) c720tll_closed c720tlr_closed
theorem c720trl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trl.values = true := by
  decide +kernel
theorem c720trr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trr.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c720trl c720trr (by decide +kernel) c720trl_closed c720trr_closed
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 729539297
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03dcc004f00100304330c00004300c000c33030cc0303001
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cf300e300cc00f300038c00e303f4003200cc8300e
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 742339297
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f7f03dfc00400c1cc0f7300c0cc30f030000c33030fc0c0f001
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cc0cf33c0fbf03e300cc03320c0f8f0fd0c3f730fdfc3f7303e
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 745539297
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc0cf3cc0f803320c0f8c033cc0f4f00100307300c000c330300cc30c0fd
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 751939297
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d303f7f00100307303dcc030330c000c33030fc0c0f001
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033ccc0333c0cff033cc0f8f03efc3f403320c0fbf03e
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 761539297
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ccc033303cc303e303f40332cc0fb303d00304303d0cc300030cc0c3300c3c00400fd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 716747297
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f400c1303f4f00c000c33030cc030330c
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc30f3cc3cfc03300ccb300e300ccc0f3
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 719947297
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc0332cc038c0330cc3000c1000c33030cc030c0fd
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 726347297
noncomputable def c728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c30033c00ccc030000c000c03030cc0c3000c
noncomputable def c728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f700fd303f700c13cc33f30c0030400fd
noncomputable def c728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c728tll c728tlr
noncomputable def c728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3000cf0033300cc300ec0cc8c332f0ccb300e
noncomputable def c728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cfccf3033cf0cf3333cc3cf3
noncomputable def c728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c728trl c728trr
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c728t⟩
theorem c728tll_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tll.values = true := by
  decide +kernel
theorem c728tlr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tlr.values = true := by
  decide +kernel
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c728tll c728tlr (by decide +kernel) c728tll_closed c728tlr_closed
theorem c728trl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trl.values = true := by
  decide +kernel
theorem c728trr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trr.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c728trl c728trr (by decide +kernel) c728trl_closed c728trr_closed
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 742347297
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0cc3000c1303f7f030000c330303c0c3300c
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3fc0f8c033303cf303e3c3f7f0fd00cc8f03e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 745547297
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3033cf303e00cc8303e300ccf00100307300c000c330300cc30c0fd
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 751947297
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400c1303f7300c000c33030fc0c0330c
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff033303ccc03300ccb303efc0f8f033
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 761547297
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc0332cc0f8c0330cc3000c1000c33030cc030c0fd
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 4547155297
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f400c1303f4f00c000c33030cc030330c
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03f30f3033ccc0f300cc8c033f00cc30f3
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 8387155297
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c30033c00ccc030000c000c03030cc0c3000c
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f700fd303f700c13cc33f30c0030400fd
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3300ccc0f3f03cc0033c0cc8c332f0ccb0033
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03ffcf30c03f3cf3333cfccf30f3ccfcf3
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 9667155297
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d303f7303d300f4303d3c0f7300c0cc30f030000c33030fc0c000c1
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03c0cf3fc0ccc0f3cc03cc033cc0cff0fdcc3f4f0fd00cc8f033
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 22467155297
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3cc0fc0332300ccc0f30cc3000c1000c33030cc030c0fd
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
