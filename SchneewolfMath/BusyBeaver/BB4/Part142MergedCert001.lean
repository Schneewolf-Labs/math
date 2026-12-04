import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c737M : Machine 4 := unpackMachine4 1987171297
noncomputable def c737tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4dc64a1c001376ea8724a9000050c4d2376dd4300048064a1c000176dc601348800050c000000006022a48000180929200006022a9000050c
noncomputable def c737tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d2201dd4d3b48ddb76a88aa576ddaa24a95db76a892a401ddaa1348ddb76a8c52201ddaa3b4880776a88aa401ddaa3148ddb76a8
noncomputable def c737tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325132117672) c737tllll c737tlllr
noncomputable def c737tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ab176ea8f22a95db753492a576dd4d000c5dbaa3c4d2376dd4d3148ddb7534ed2201dd4d22a9007753492a401dd4d3b48ddb7534
noncomputable def c737tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1376ddb4134eddbaa3cc53b76ea8f3b4eddbaa3c003b76ea8f22aeddbaa3c4d3176ea8f314c5dbaa3ced3176ea8f24aeddbaa3c
noncomputable def c737tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520170342972) c737tllrl c737tllrr
noncomputable def c737tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386716419380) c737tlll c737tllr
noncomputable def c737tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc53b76ddb422aeddb76d092bb76ddb4134eddb76d0c53176ddb43b4c5db76d08ab176ddb424ac5db76d04d3176ddb4000eddb76d0
noncomputable def c737tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7683bb6f1418a0eedbc556283bb6f1698a0eedbc55494000ee9400036edba50000000c80400036e3201a454000ee9409a0eedbc5
noncomputable def c737tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4075619579600) c737tlrll c737tlrlr
noncomputable def c737tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54943bb75255da36edbc5a768dbb6f169150eedd495628dbb6f1698a36edbc5a7683bb6f1409a36edbc50628dbb6f141da36edbc5
noncomputable def c737tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5768dbb758558a36edd61a628dbb75841da36edd615494dbb758409a36edd615494dbb752400036edd61a454dbb758418a36edd61
noncomputable def c737tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823193288009) c737tlrrl c737tlrrr
noncomputable def c737tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1501643594693) c737tlrl c737tlrr
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3319494352) c737tll c737tlr
noncomputable def c737trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa768dbb6fd698a36edbf50768dbb6fd55da36edbf50268dbb6fd418a36edbf50000dbb6fd691536edbf55494dbb6fd558a36edbf5
noncomputable def c737trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ab176e9f4a4a95dba7aa001376e9f4800c5dba7d2c52376e9eabb48ddba7aa00017190e080005dba3824d2376e9eaa2a95dba7aa
noncomputable def c737trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c737trlll c737trllr
noncomputable def c737trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa454000120d34eddba7d2c53b76e9f4bb4eddba7d2003b76e9f4a2aeddba7d24d3176e9f4b14c5dba7d2ed3176e9f4a4aeddba7d2
noncomputable def c737trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x768dd3f11c18a374fc475628dd3f11e98a374fc470268db8e24c000374fc270000321d20c00037474830268000e24c09a374fc47
noncomputable def c737trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041124483) c737trlrl c737trlrr
noncomputable def c737trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520170342354) c737trll c737trlr
noncomputable def c737trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd3fb8d5250eed95fa454dbb657d52536ed95fa454000e57d525000395fa768dd3f11e915374fecb5494dd3fb2e9150eed95f
noncomputable def c737trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6283bb63ad5da374fee3a768dd3fb8c09a0eed8eb5628dd3fb8e98a374fee35494dd3fb8c09a374fee30628dd3fb8c1da374fee3
noncomputable def c737trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823193689827) c737trrll c737trrlr
noncomputable def c737trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5768dbb63ad58a36ed8eba628dbb63ac1da36ed8eba7683bb63ac09a36ed8eba6283bb63ac1da0eed8eb57683bb63ac18a36ed8eb
noncomputable def c737trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa768dd3f1de98a374fc770768dd3f1dd5da374fc770268dd3f1dc18a374fc770000dd3f1de915374fc775494dd3f1dd58a374fc77
noncomputable def c737trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876075071723) c737trrrl c737trrrr
noncomputable def c737trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480168757483) c737trrl c737trrr
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1501685939271) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876075072865) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2edd5db700eedbb4776dc6400c8db8c0018000), (unpackWindows 28 3 5 0xed3b8a7534ec95d8aba0077b4c62984d3125622ac0018a768aed01da531456280c5009a49528aa5da47148a691549548a80048000), c737t⟩
theorem c737tllll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tllll.values = true := by
  decide +kernel
theorem c737tlllr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlllr.values = true := by
  decide +kernel
theorem c737tlll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325132117672) c737tllll c737tlllr (by decide +kernel) c737tllll_closed c737tlllr_closed
theorem c737tllrl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tllrl.values = true := by
  decide +kernel
theorem c737tllrr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tllrr.values = true := by
  decide +kernel
theorem c737tllr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520170342972) c737tllrl c737tllrr (by decide +kernel) c737tllrl_closed c737tllrr_closed
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386716419380) c737tlll c737tllr (by decide +kernel) c737tlll_closed c737tllr_closed
theorem c737tlrll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlrll.values = true := by
  decide +kernel
theorem c737tlrlr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlrlr.values = true := by
  decide +kernel
theorem c737tlrl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4075619579600) c737tlrll c737tlrlr (by decide +kernel) c737tlrll_closed c737tlrlr_closed
theorem c737tlrrl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlrrl.values = true := by
  decide +kernel
theorem c737tlrrr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlrrr.values = true := by
  decide +kernel
theorem c737tlrr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823193288009) c737tlrrl c737tlrrr (by decide +kernel) c737tlrrl_closed c737tlrrr_closed
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1501643594693) c737tlrl c737tlrr (by decide +kernel) c737tlrl_closed c737tlrr_closed
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3319494352) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trlll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trlll.values = true := by
  decide +kernel
theorem c737trllr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trllr.values = true := by
  decide +kernel
theorem c737trll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c737trlll c737trllr (by decide +kernel) c737trlll_closed c737trllr_closed
theorem c737trlrl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trlrl.values = true := by
  decide +kernel
theorem c737trlrr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trlrr.values = true := by
  decide +kernel
theorem c737trlr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041124483) c737trlrl c737trlrr (by decide +kernel) c737trlrl_closed c737trlrr_closed
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520170342354) c737trll c737trlr (by decide +kernel) c737trll_closed c737trlr_closed
theorem c737trrll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trrll.values = true := by
  decide +kernel
theorem c737trrlr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trrlr.values = true := by
  decide +kernel
theorem c737trrl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823193689827) c737trrll c737trrlr (by decide +kernel) c737trrll_closed c737trrlr_closed
theorem c737trrrl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trrrl.values = true := by
  decide +kernel
theorem c737trrrr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trrrr.values = true := by
  decide +kernel
theorem c737trrr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876075071723) c737trrrl c737trrrr (by decide +kernel) c737trrrl_closed c737trrrr_closed
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480168757483) c737trrl c737trrr (by decide +kernel) c737trrl_closed c737trrr_closed
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1501685939271) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876075072865) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 5827171297
noncomputable def c738tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2564db3db3ca255936cf6cf289564c00db3ca000096df8161c2564c00db3ca1c6130036cf280002400c45870959300000a0c2564db3db28314309000003000000000000c0132890000030000001b3db0c0000096c31161c
noncomputable def c738tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4ca71b3db7d81431c6cf6df6071895b3db3d6095a56cf6cf5895695b3db3d60001c6cf6df604ca95b3db3d6000096cf6cf5800095b3db3d6132946cf6df304ca5000db7cc143140036df3050c51b3db7cc143256cf6cf58
noncomputable def c738tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 499261711503144) c738tllll c738tlllr
noncomputable def c738tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x95695b7e05a31c6256df8168c50c95b7e05a3000256df8168c4ca95b7e05a3095a56df8168c9564db3db29f1c6130036ca7c2564db3db29f095930036ca7c95671b3db7d81c61c6cf6df609564c00db29f1c6136cf6ca7c
noncomputable def c738tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x189560db3db4d01c6036cf6d34c9560db3db4d0255836cf6d34a9560db3db4d5a55836cf6d34c50c0000db2500000f6cf6c9584ca0000db2500000f6c3100564ca0000db252943000036c9402560db3db4d
noncomputable def c738tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c738tllrl c738tllrr
noncomputable def c738tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164499075555168) c738tlll c738tllr
noncomputable def c738tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x59c60f6cf6d3587183db3db4d29c60f6cf6d3589563db3db4d01c60f6cf6d34c7183db3db4d32558f6cf6d3409563db3db4d2a558f6cf6d3587180db3db4d31c6036cf6d3567180db3db4d00958f6cf6d3569563db3db4d
noncomputable def c738tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x958f6df81c409563db7e07129430f6df81c564ca3db7e07161328f6df81c4c50c3db7e07131430f6df814584ca3db7e05129430f6df8144c50c0db7e0516132836df8144a50c0db7e05159328f6df814400003db7e071
noncomputable def c738tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 392293953036369) c738tlrll c738tlrlr
noncomputable def c738tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x31430f6cf6e5402563db3db9561328f6cf6e5400003db3db9559328f6cf6e54a50c3db3db9559c60f6df81c4a7183db7e07131c60f6df81c589563db7e07132558f6df81c569563db7e07101c60f6df81c587183db7e071
noncomputable def c738tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x6df807022564db7e044a800000031070259c60f6cf6e5587183db3db9500001b0c41c0807183db3db9529c60f6cf6e5569563db3db952a558f6cf6e54c9563db3db9562558f6cf6e54c7183db3db95
noncomputable def c738tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 10266007034773) c738tlrrl c738tlrrr
noncomputable def c738tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 186187867742321) c738tlrl c738tlrr
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183721750944589) c738tll c738tlr
noncomputable def c738trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x50c71b7e08d88959c6df8236200071b7e08d8a55a56df8115a71895b7e04569329c6df8236250c95b7e0456800256df8115a4ca95b7e0456943146df823327184db7e044a932946df8233200025b7e0456895a56df8115a
noncomputable def c738trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x50c5000db30fd32946cf6cc3f00001f811709c02560000d31300958f6c34c4d32940036cc3f4ca500000303c00000c41c90300001f807240ca50c0000090371871b7e08d8964ca00000903314300000240d431400000c0f
noncomputable def c738trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 657080301658978) c738trlll c738trllr
noncomputable def c738trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1c61f811713ca7187e045c4f5a559f811713ca9567e045c4f32559f811713d89567e045c4f00959f811713e559c6df8184771871b7e0611d431c6df8184700071b7e0611d329c6df8184725671b7e0611c09567e045c4f
noncomputable def c738trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x184ca0db3d46f2943036cf51bcc50c0000d46f61328000351bca50c0000d46f5932836cf51bca50c7e08e55331431f823954d64ca7e08e55359c61f811713d87187e045c4f61329f823954d64ca0000d46f
noncomputable def c738trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218908007357519) c738trlrl c738trlrr
noncomputable def c738trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355229983231039) c738trll c738trlr
noncomputable def c738trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x32559f82395cd69567e08e57302559f82395ccc50c7e08e57300959f82395cca9567e08e57361329f82395cc00007e08e57359329f82395cca50c3db3d46f59328f6cf51bd84ca3db3d46f31430f6cf51bca50c7e08e573
noncomputable def c738trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x29c6036df4e0cc7180db7d3836255836df4e0cc9560db7d3835a55836df4e0c07180db7d3830255836df4e0d87187e08e5730095836df4e0cc7187e08e57301c61f82395cca7187e08e57359c61f82395cca9560db7d383
noncomputable def c738trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432479551415667) c738trrll c738trrlr
noncomputable def c738trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1f811725d64ca7e045c9759c60f6df4e0ca7183db7d38331c60f6df4e0d87183db7d38362558f6df4e0cc9563db7d3835a558f6df4e0c09563db7d38361c6036df4e0c02563db7d3832a558f6df4e0c07183db7d383
noncomputable def c738trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x167187e045c9761c61f811725ca7187e045c9762559f811725c07187e045c9731c61f811725ca9567e045c9732559f811725c02567e045c9729431f811725cc50c7e045c9702559f811725d69567e045c97
noncomputable def c738trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427480209185943) c738trrrl c738trrrr
noncomputable def c738trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394827983737731) c738trrl c738trrr
noncomputable def c738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 216655560168559) c738trl c738trr
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 657041646948650) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x6df80f6df0db7db3db0036cf6cf0db3db0c400310f6c30000c0000), (unpackWindows 34 3 6 0x7189655a52569543254ca94002571872559c25671431c4ca70001c61c61671831c60a71801c6189565a558c9562a55809560095943144ca51c6139564c959331430a50c6132964ca000240000), c738t⟩
theorem c738tllll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tllll.values = true := by
  decide +kernel
theorem c738tlllr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlllr.values = true := by
  decide +kernel
theorem c738tlll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 499261711503144) c738tllll c738tlllr (by decide +kernel) c738tllll_closed c738tlllr_closed
theorem c738tllrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tllrl.values = true := by
  decide +kernel
theorem c738tllrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tllrr.values = true := by
  decide +kernel
theorem c738tllr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c738tllrl c738tllrr (by decide +kernel) c738tllrl_closed c738tllrr_closed
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164499075555168) c738tlll c738tllr (by decide +kernel) c738tlll_closed c738tllr_closed
theorem c738tlrll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrll.values = true := by
  decide +kernel
theorem c738tlrlr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrlr.values = true := by
  decide +kernel
theorem c738tlrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 392293953036369) c738tlrll c738tlrlr (by decide +kernel) c738tlrll_closed c738tlrlr_closed
theorem c738tlrrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrrl.values = true := by
  decide +kernel
theorem c738tlrrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrrr.values = true := by
  decide +kernel
theorem c738tlrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 10266007034773) c738tlrrl c738tlrrr (by decide +kernel) c738tlrrl_closed c738tlrrr_closed
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 186187867742321) c738tlrl c738tlrr (by decide +kernel) c738tlrl_closed c738tlrr_closed
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183721750944589) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738trlll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trlll.values = true := by
  decide +kernel
theorem c738trllr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trllr.values = true := by
  decide +kernel
theorem c738trll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 657080301658978) c738trlll c738trllr (by decide +kernel) c738trlll_closed c738trllr_closed
theorem c738trlrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trlrl.values = true := by
  decide +kernel
theorem c738trlrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trlrr.values = true := by
  decide +kernel
theorem c738trlr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218908007357519) c738trlrl c738trlrr (by decide +kernel) c738trlrl_closed c738trlrr_closed
theorem c738trl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355229983231039) c738trll c738trlr (by decide +kernel) c738trll_closed c738trlr_closed
theorem c738trrll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrll.values = true := by
  decide +kernel
theorem c738trrlr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrlr.values = true := by
  decide +kernel
theorem c738trrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432479551415667) c738trrll c738trrlr (by decide +kernel) c738trrll_closed c738trrlr_closed
theorem c738trrrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrrl.values = true := by
  decide +kernel
theorem c738trrrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrrr.values = true := by
  decide +kernel
theorem c738trrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427480209185943) c738trrrl c738trrrr (by decide +kernel) c738trrrl_closed c738trrrr_closed
theorem c738trr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394827983737731) c738trrl c738trrr (by decide +kernel) c738trrl_closed c738trrr_closed
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 216655560168559) c738trl c738trr (by decide +kernel) c738trl_closed c738trr_closed
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 657041646948650) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 8387171297
noncomputable def c739tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00cfc330f00fcc33f30cf3c33c300ccc33030000c030300f0c33330
noncomputable def c739tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cccff3330cc0fc333f0ccf3333c0c0cc333ff003fc03ff0cc033330c
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c739tll c739tlr
noncomputable def c739trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3330ccc0f3233ff40332300ccccfd30ff4c0fd03f0400fd033f40ffd
noncomputable def c739trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf30c3ccf0f3333ccff33003cccf3303cc0cf330fcccc0f
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c739t⟩
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tll.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlr.values = true := by
  decide +kernel
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trl.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trr.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 10947171297
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0333c0c0ffc333f003fc33ff0cf3c33f30cc3c33c30000c33030cccc033f0
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd333f40fc1303f4c3fdcff333cccccf333f0cccc303f0ccc33000c1
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cccc0f3330cf3f32300ccc33303cc83332ccccb3c32cc0c83c3200cc83f32
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0033cc0cf3333ccc0f30c3ccff3333ccc3f33003ccf0f
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c741M : Machine 4 := unpackMachine4 12227171297
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c3ffc3300c0ffc0f3f003fc33ff00cfc330f03c3c0f030000c330300c3c333f0
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd00ff4c3fd0c3f40fc1303f730fdcff300fcc33f30c3cccc33003ccccf3000c1
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33ccccc0f3330ccf303300ccc3333300cc033203cc83ffd03ff4cffdcfff43033
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf03f3f0fcfc0f3cc0cf00f3cc3cf0033ccff33003c0cf3cfcccc0f330fcf00cf
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 14787171297
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff3000c1cc330330c0fc3333cccffc00ff00ffc033f0000c33030ccfc3300c
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff300fcc3f333fccc0ff303cc0f32300cccffd303f40ffd00cc80cf3
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 18627171297
noncomputable def c743tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22a98077c349b6601df0d00048064a1c0013719287134880777a8000177dc601348800050c000000006022a480001809b520000601348ddf750c
noncomputable def c743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6438200017190e0b1368003ba50000fbbee9409a0eefbc5a454000ee955368003ba5001377ddf4000000032010000fb8c805b368003ba5
noncomputable def c743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2716969958452) c743tll c743tlr
noncomputable def c743trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22a9ddf76bf9b6777ddafc09a3ee38938aa601ddafe6d980776bf9b660001a3e789800068f6cda000120f13680004830000321d20c09a0003893
noncomputable def c743trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6cdafbbe77db368eef9dfa454fbbe77d536beef9dfc4f0000e77e9150eef9df6cda000e77d53c00039df6cf0000e77d5368eef9df
noncomputable def c743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457738758623) c743trl c743trr
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823135691907) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5df700eefbbc777dc6400c8fb8c0018000), (unpackWindows 14 3 5 0x313c367854f004d2789cdb38aa69a47136b66d54db48a80048000), c743t⟩
theorem c743tll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tll.values = true := by
  decide +kernel
theorem c743tlr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlr.values = true := by
  decide +kernel
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2716969958452) c743tll c743tlr (by decide +kernel) c743tll_closed c743tlr_closed
theorem c743trl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trl.values = true := by
  decide +kernel
theorem c743trr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trr.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457738758623) c743trl c743trr (by decide +kernel) c743trl_closed c743trr_closed
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823135691907) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 21187171297
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30733cccff303f0ccc030330ccc3303ff0ccfc00ff0cc3c00030cc0c030f00cfc33ff0
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff30ffccff3033ccc3f3300fcc03300cc80f3203ff4c0fd00ff4c3fd33ff4c0f3
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 23747171297
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc333ff0cc030330cccfc00ff0000c330300cfc03ff0
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd03f04c0fd03ff73fcc0cf3333cc0ff3000c1
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cc3ff2cffc8c0330cfcb33f203cc830f2cc3c80ff2
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc03f30fcc0ff333fccc0ff
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 25027171297
noncomputable def c746tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0fcfc00ff00ffc333f0000c330300cfc0f3f0
noncomputable def c746tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3303f0ccc333f00cfffc3300c3c030330c
noncomputable def c746tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c746tlll c746tllr
noncomputable def c746tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcc33f33cfcc0ff33f3cc0cf3333cc3cf300fcc
noncomputable def c746tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff40ffd33ff4c0fdfff3000c103f07c0fd
noncomputable def c746tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c746tlrl c746tlrr
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c746tll c746tlr
noncomputable def c746trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3300cfc033303cc0332cfff4fffdffff40f32
noncomputable def c746trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfccc3f33c3cff0f3033cc33f3
noncomputable def c746trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c746trll c746trlr
noncomputable def c746trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fffffccc03ff00ff3ff333fcfcff30ffccfff3
noncomputable def c746trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fff0fff33fffc3ff00fff03ff30ffc0fff
noncomputable def c746trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c746trrl c746trrr
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c746t⟩
theorem c746tlll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlll.values = true := by
  decide +kernel
theorem c746tllr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tllr.values = true := by
  decide +kernel
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c746tlll c746tllr (by decide +kernel) c746tlll_closed c746tllr_closed
theorem c746tlrl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlrl.values = true := by
  decide +kernel
theorem c746tlrr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlrr.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c746tlrl c746tlrr (by decide +kernel) c746tlrl_closed c746tlrr_closed
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trll.values = true := by
  decide +kernel
theorem c746trlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trlr.values = true := by
  decide +kernel
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c746trll c746trlr (by decide +kernel) c746trll_closed c746trlr_closed
theorem c746trrl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trrl.values = true := by
  decide +kernel
theorem c746trrr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trrr.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c746trrl c746trrr (by decide +kernel) c746trrl_closed c746trrr_closed
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 729579297
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c1e01d58a40985593abd000166588040000003201000156588060f50003aa54c1f3ab2760004b2c481c4c1e3ab2761307800050c00000000601ea4800018000120192071307b2cc9d8
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98559679302616659e4c000588748383d4000120c0000c874830260000de4c0004eacb260000cb32c9800000643820012c9d5904004d5966410000cb10e080980eacb3e
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40896117437) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5996ab2cc9d403ad993ab26cb327560eac658801900018000), (unpackWindows 5 3 5 0x1304c1f07a80048000), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40896117437) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 745579297
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc0cf333cf8033203cf8c033ccf0400c10cf07300c000c330300cc30c0fd
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1987187297
noncomputable def c749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c30ff033c03f03cc003030c033003c000c
noncomputable def c749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdcf070c10f040fdff333cc3f33cccc330ccc0f300c1
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c749tll c749tlr
noncomputable def c749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3cccf0330ccc0f3ffcb3f23fcbf32ccc8f320fc8033
noncomputable def c749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3fff3cfccff3003c0cf
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tll.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tlr.values = true := by
  decide +kernel
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trl.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trr.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 3267187297
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x301ff30001f333f0c3330fccf030ff03030f3000c0c3033c0f0c
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c83fdcff703203f433dccf403dc3043c1c0f70fd
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf3cccfff2c0cc0f3cfcbcf20fcb0f2fcc80f233c8ff2
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033f00fcc3cff30fcf3f3ffcf0cf
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 5827187297
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3c33f0c3330ff03030f3000c0c3033c3c0c
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc8f32fcc83fdcff40fd03070c1c3f4332
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff333cfcf30fcf33303cf033ffc80330ccf0f3
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c30f003f00fcc3cccf
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 8387187297
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc33ff0cc3c03f30cfcc33cf0cccc33c300ccc33030000c030300f0c00f30
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330400fdcff3333cc0ff3000c1cf3333f0ccc333330ccf030330c0fc3033cc
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cc3ff2cffc8cc330cfc8033200fc8c3fd033f4ccfd33ff733f2
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf3333ccf0f3033cc3cf3303ccff33003cc3f3033ccccf303fccc30f
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 10947187297
noncomputable def c753tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c80332cc0c8cffd0c0c83c32333f400c1303f733cccc3333ccccff30c3fd
noncomputable def c753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c753tll c753tlr
noncomputable def c753trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc0cf330cccc033330cccf330ffc833f2ccfc83f32cccc80f32cfccb3ff2
noncomputable def c753trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3ccccf3033c0ccf30f3cc30f33c3cc00f30fcccff33303c00cf
noncomputable def c753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c753trl c753trr
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c753t⟩
theorem c753tll_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tll.values = true := by
  decide +kernel
theorem c753tlr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tlr.values = true := by
  decide +kernel
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c753tll c753tlr (by decide +kernel) c753tll_closed c753tlr_closed
theorem c753trl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trl.values = true := by
  decide +kernel
theorem c753trr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trr.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c753trl c753trr (by decide +kernel) c753trl_closed c753trr_closed
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 14787187297
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb3fd0ccb33203f70fdff300c1c3043fd
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333cfc8ff2ffc80f3
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 21187187297
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0300ff00ffc33ff0cc3c033f0000c330300c3c333f0
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff400c103f04c0fdccf303fcc0fc3330cc0cf333fcc
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc0ff20ffcb3ff203cc833f203ff4cffd00ccb33f2
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcc3ff03ffccff3033ccc3f303fccc03f
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23747187297
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfc800c1303f403320cc3033cc000c33030cc0303fcc
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff30ffc0fff303cc0cf30ffcb3ff2300cc0ff3
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 4 3 2 0xcc3300), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 25027187297
noncomputable def c757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb3fd0ccb33203f70fdff300c1c3043fd
noncomputable def c757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c757tll c757tlr
noncomputable def c757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333cfc8ff2ffc80f3
noncomputable def c757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c757trl c757trr
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tll_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tll.values = true := by
  decide +kernel
theorem c757tlr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tlr.values = true := by
  decide +kernel
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c757tll c757tlr (by decide +kernel) c757tll_closed c757tlr_closed
theorem c757trl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757trl.values = true := by
  decide +kernel
theorem c757trr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757trr.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c757trl c757trr (by decide +kernel) c757trl_closed c757trr_closed
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 1987195297
noncomputable def c758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f033c033000c0c303cc0ff0
noncomputable def c758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f43c103070c1cf043cc3f30cccfc300ccf333fcc
noncomputable def c758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c758tll c758tlr
noncomputable def c758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f30ccf333c3cff3200cf332cff43323ccb033
noncomputable def c758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cccf033f0cff33f00f0c3fff3cfccff3003f30f
noncomputable def c758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c758trl c758trr
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tll_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tll.values = true := by
  decide +kernel
theorem c758tlr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tlr.values = true := by
  decide +kernel
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c758tll c758tlr (by decide +kernel) c758tll_closed c758tlr_closed
theorem c758trl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trl.values = true := by
  decide +kernel
theorem c758trr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trr.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c758trl c758trr (by decide +kernel) c758trl_closed c758trr_closed
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 4547195297
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c800c1303f7c0fd0cc30f0cc000c33030cc033f0cc
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fccfccf3f3fcfcc0cf3300ccc0f3f03cc33f3
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 8387195297
noncomputable def c760tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33330cf0c0fc300ccc0f030000c03030cc0c03c30
noncomputable def c760tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ccf3c333f0cffc0ff3003cc03f30cfcc330f0
noncomputable def c760tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c760tlll c760tllr
noncomputable def c760tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccccc330f0cc0f3333f0c0cc33330c0fc3030cc
noncomputable def c760tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0330400fd303f4ffccccf30f3cccff3000c1
noncomputable def c760tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c760tlrl c760tlrr
noncomputable def c760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c760tll c760tlr
noncomputable def c760trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3333ff40332300cf3cfd033f4ccfd0f3f4c3fd
noncomputable def c760trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff330fcc33f3ccfccccf333cccc0f3033cc03f3
noncomputable def c760trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c760trll c760trlr
noncomputable def c760trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0f30c3fc30f33c3ccc0fcffccc00ff003fcc0f
noncomputable def c760trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3fc3cf33f3c03cff033ccccff333cc3cf
noncomputable def c760trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c760trrl c760trrr
noncomputable def c760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c760trl c760trr
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c760t⟩
theorem c760tlll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlll.values = true := by
  decide +kernel
theorem c760tllr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tllr.values = true := by
  decide +kernel
theorem c760tll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c760tlll c760tllr (by decide +kernel) c760tlll_closed c760tllr_closed
theorem c760tlrl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlrl.values = true := by
  decide +kernel
theorem c760tlrr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlrr.values = true := by
  decide +kernel
theorem c760tlr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c760tlrl c760tlrr (by decide +kernel) c760tlrl_closed c760tlrr_closed
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c760tll c760tlr (by decide +kernel) c760tll_closed c760tlr_closed
theorem c760trll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trll.values = true := by
  decide +kernel
theorem c760trlr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trlr.values = true := by
  decide +kernel
theorem c760trl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c760trll c760trlr (by decide +kernel) c760trll_closed c760trlr_closed
theorem c760trrl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trrl.values = true := by
  decide +kernel
theorem c760trrr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trrr.values = true := by
  decide +kernel
theorem c760trr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c760trrl c760trrr (by decide +kernel) c760trrl_closed c760trrr_closed
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c760trl c760trr (by decide +kernel) c760trl_closed c760trr_closed
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 21187195297
noncomputable def c761tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0cc0303ff03cfc00ff0cffc0f0f00cfc030f0000c33030cc3c333f0
noncomputable def c761tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd00ff400c1cff30ffcc03f0733cc3cf30f0cc0fc3330cc0cf303fcc
noncomputable def c761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c761tll c761tlr
noncomputable def c761trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f30cfccc0f303cc8c033033cc3ffdcfff40ffd0cff733fd33ff40332
noncomputable def c761trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffff3fffc3fff03fcc3ff03ffcc03ff00fc3ff303fcccff3cffccc0ff
noncomputable def c761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c761trl c761trr
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xfcc3300), c761t⟩
theorem c761tll_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tll.values = true := by
  decide +kernel
theorem c761tlr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tlr.values = true := by
  decide +kernel
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c761tll c761tlr (by decide +kernel) c761tll_closed c761tlr_closed
theorem c761trl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761trl.values = true := by
  decide +kernel
theorem c761trr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761trr.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c761trl c761trr (by decide +kernel) c761trl_closed c761trr_closed
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 8387155357
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f0c0307cf000c3c30fcc0c0c
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0ffc3cf333ff433230cc0f3
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 21187155357
noncomputable def c763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40c1f330fccff3003d
noncomputable def c763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c763tll c763tlr
noncomputable def c763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccfffd33f7cfd3ff4332
noncomputable def c763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff333cfcf33fcfc3f
noncomputable def c763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c763trl c763trr
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tll_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tll.values = true := by
  decide +kernel
theorem c763tlr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tlr.values = true := by
  decide +kernel
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c763tll c763tlr (by decide +kernel) c763tll_closed c763tlr_closed
theorem c763trl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trl.values = true := by
  decide +kernel
theorem c763trr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trr.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c763trl c763trr (by decide +kernel) c763trl_closed c763trr_closed
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 751859377
noncomputable def c764tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00c0c033300c3c030f0f0000c0f030fc0c3f0f0
noncomputable def c764tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d0030700c1c00340001ccc30f30cfcc330001
noncomputable def c764tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c764tlll c764tllr
noncomputable def c764tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cdfc33433cdccf3730cd30337c0cd0c334f0cd
noncomputable def c764tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ec0cc8c332f0ccbc032000cb0032300c80332
noncomputable def c764tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c764tlrl c764tlrr
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c764tll c764tlr
noncomputable def c764trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3efc0f80c3ec30fb303e300fbc03e0c0f8f03e
noncomputable def c764trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cc0ccf033fc0cffc3e0f0fb3c3e3f0f83033
noncomputable def c764trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248894) c764trll c764trlr
noncomputable def c764trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3f03cc30f3cc3cf00f33cccff333003ccc0f3
noncomputable def c764trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cfccf3033cf0cf3333cc3cf3
noncomputable def c764trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c764trrl c764trrr
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c764t⟩
theorem c764tlll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlll.values = true := by
  decide +kernel
theorem c764tllr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tllr.values = true := by
  decide +kernel
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c764tlll c764tllr (by decide +kernel) c764tlll_closed c764tllr_closed
theorem c764tlrl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlrl.values = true := by
  decide +kernel
theorem c764tlrr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlrr.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c764tlrl c764tlrr (by decide +kernel) c764tlrl_closed c764tlrr_closed
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trll.values = true := by
  decide +kernel
theorem c764trlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trlr.values = true := by
  decide +kernel
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248894) c764trll c764trlr (by decide +kernel) c764trll_closed c764trlr_closed
theorem c764trrl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trrl.values = true := by
  decide +kernel
theorem c764trrr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trrr.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c764trrl c764trrr (by decide +kernel) c764trrl_closed c764trrr_closed
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 751891377
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0c0c33cf000c3c30fcc3ff0
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc3323334fcd00c803e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 751899377
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13030f0c0007cf000c3c30fcc3ff0
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc3323334fcd00c803e
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 751907377
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340c1f333fcc3334f0c3033c0cf3c0030f0c3f30ffc3f0c
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303ccf33fccccf330ccf3efcfbc3e00f8c3e0cfbc33
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 751971377
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccc33233f4ffd00f83cc3030f0cf3c0030f0c3f30ffc00c1
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 751979377
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c0c3c33cf000c3c30fcc3ff0
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc33233f43fd3ff403e
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 17350243397
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133073f03030f0c03c30f000c3030ccc03f0
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0e03cc03f3cc8c0e3f04c320cc830e
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 17353443397
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc03f30383323cc8f0ec3073010304f0c00c0c0cc004c32
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 17385443397
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc03f30f83323cc8f3ef307f010304f0c00c0c0cf004c32
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 18627091397
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc333ccc0f33f3433203040cd3334033
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 18627099397
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13030f0c0007cf000c3c30fcc3ff0
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3303cc3323334fcd00c8c33
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 18627171397
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c0f30ff0ffc0c0c33c3cf000c3c30fcc03f0
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3333ccc0f33ff43320f04cfd0ff4c33
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 18627179397
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c0c3c33cf000c3c30fcc3ff0
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3303cc33233f43fd3ff4c33
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 707059437
noncomputable def c777tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33cfccf0333c3c0f3f03ccccf3f0f00c0f3f030000c0f0303c3c3303c
noncomputable def c777tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cd0cf3730cdf033430cd3c334c00df003700c1c000400c1c0034c0cd
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c777tll c777tlr
noncomputable def c777trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3303cfc332c0cc8c332003ccc032f00c800323cf37f3cdc00c80332
noncomputable def c777trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33cc3cf3cf3cc0cf3c33ccf0f30c3cf30f3fc3ccccf3
noncomputable def c777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c777trl c777trr
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c777t⟩
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tll.values = true := by
  decide +kernel
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlr.values = true := by
  decide +kernel
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777trl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trl.values = true := by
  decide +kernel
theorem c777trr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trr.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c777trl c777trr (by decide +kernel) c777trl_closed c777trr_closed
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 710267437
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf3400cd0030700c1c0334f33c0ccf3333cfc3c000300c0c0f0f0c00f3f33c
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f0338000e30338c33200ccb0332f0cc80cf3
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 713467437
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccf3f33cfc0f0333ccccf3f0f00c0f3f030000c0f0303c3c0f03c
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf37f0cd0cf3733cd0c33730cd0030700c1c0034f0cd
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3f0038c0cef0338c332f0cc80332300cbc032c0cc8c00e
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cfccf30f3cf3cf3033cf0cf3cc3ccf0f3fc3ccccf3
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 726267437
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c0c3c3cf0f3000c0c30f0c3f30
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c3b30ec33800e3334fcd0ccb00e
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 729467437
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013cf00013007cf000c3c30fcc0c3c
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c03b30ec3383323334fcd00c800e
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 758267437
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c0304ff0ffc0c3c33c3cf000c3c30fcc03f0
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe03cc0fec3f83fe0ccb03e33343cd3f3733e
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 761467437
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130f0f3c0307cf000c3c30fcc3ff0
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ccfb0fecffb03e3334fcd0cc833e
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 1987075437
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf303c3fc3cf00fc3ff003c0f30fcc3c3000c0c300cc0cf0
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304ffcf3f03fcfff3f3c03f333cf0f033c3cf0cfc
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc83323f37fcdcccbccd0f370cdcf040cd33373cd
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cccf033f0cff33f00f0c3fcf3c3cccf3003f30f
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 8387075437
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c0c3c3cf0f3000c0c30f0c3f30
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03c30fcc3c0f33334fcd0cc800f
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 10947075437
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f3c0307cf000c3c30fcc0c3c
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033c0f330c83323ccb00f
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 21187075437
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c0304ff0ffc0c3c33c3cf000c3c30fcc03f0
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff0cc80f333343cd3f3703f
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 707091437
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfcd0cc8ccd0cf0f3c03043cd
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 707099437
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300c833233340c10c34fcd3cf3ff030f3f3000c3c30f3c0001
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 710307437
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320c38ccd03043c13f34c3c0fc3ff003c0030f0c3f30f3c0f3c
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 713507437
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f33f343c133343323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 716707437
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfff00c1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff303ccf0efc383f3cfcb0f20fc83323f37fcd03c830e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 719907437
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333c3ccf3303c3c0f0333c3c3c3f0f0000c0f030fc0c0303c
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc833cdccf34f3cd0c33730cdcc3f000c1c0304f0cd
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ecfc380f0ec3c38cf0e30c38330e30cc8030ec0c3b330e
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcf3cf300fcf03f3c33ccccf3c03ccc0f3033cc3cf3
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 726307437
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03ccfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 729507437
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc830e3f340c133340323cf3ff030f3f3000c3c30f3c0001
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 732707437
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8ccd3f343323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 735907437
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cf0ffc0f3000c0c30f0c3f30
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00ccfcd03040cd3334332
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 742307437
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320cf83cd0304ccd3f34c3c3fc3ff033c0030f0c3f30f3c0f3c
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 745507437
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc833e3334cc13f04fcd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 751907437
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c13cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cc33e3cfbfcdf334fcd0ccbf3e
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 758307437
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc833e33340c10f04fcd30f3cf0ffc3f3000c3c3003c0f3c
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 761507437
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 764707437
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340c13334ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fff80f30ff8cfef3f8ffefcf833e3cf80f2ff343320fc80fe
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 767907437
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 1987115437
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c33203ccccd03043c13f34c3c0fc3ff003c0030f0c3f30f3c0f3c
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 8387115437
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30c3cfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 9667115437
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0cc80f33f340c133340323cf3ff030f3f3000c3c30f3c0001
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 10947115437
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc30f00c8ccd3f343323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 21187115437
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0cc80f333340c10f04fcd30f3cf0ffc3f3000c3c3003c0f3c
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 22467115437
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfcfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 710339437
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f0c3c333000c3030f0c3f30
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307f010304f3ccfc3ff030f3c01
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c811tll c811tlr
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0efc3bc0e0cc8c0e0c38ffd33f7cfdf0f43c13f07fc1fcf7ffd
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 726339437
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x307cc1f007c3c3cf3f0100f3f30f3c3c3000c0c303cc0c3c
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f3f0383323038f0e3ff4cfdf3f7f3df0f4f3d03f7ffd
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c813M : Machine 4 := unpackMachine4 729539437
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30403dfc07c013c040c10004c3c3cf3f3000c3c30f3c0c01
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f3f03800e3038f0e00c8ffdfff4cfdf0f7f3df3f4332
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 732739437
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3dfc040c1f304c3c3cf3f3000c3c30f3c3c01
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e03ccc0ef038f0e00c8332f3f4ffdfff400e
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 758339437
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c01fc04cfcfcf00fcf3f0c3cf0f3f3000c3c30f3c0f3c
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e0cc8c3e3cfbcfd3ff7f3df307c3d33f7ffd
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 761539437
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfc040c1f304c3c3cf3f3000c3c30f3c3c01
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80f330fbc3e3cf8ffdfff4cfdfcf40fdf3f4332
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 764739437
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0307cc1ff07c01f3f0ffcfff3f01
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc8c3ef0fbffd33f7cfd3ff4332
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cc3fe03f8cfef3f8ffe
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 732747437
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3cf00c133f7cf000c3c30fcc0c3c
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff0ef33bc0e0cc800e3038f0e
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 764747437
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33ffbcfe0ffbffefcf83f2f0fbffdf3f4ffd0cc8cfe
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 707171437
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccffdfff43320304cfd0ff0ffcfff3cfd
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 707179437
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc80f30ff43c133f4ffd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 710387437
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333c3ccf3303c3c0f0333c3c3c3f0f0000c0f030fc0c0303c
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4c3fc0030700c1cc3f003fcc03f0c0fc0c3f303fc
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ce0cf38c33200f3b03ce3cff403323c3f433fdccff70332
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf0cf3333cc3cf30ff3b3fce03f3b0fce33f380cf3
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 716787437
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc0fce003cc00ce00cc8000e00f3833fd0030430fd0c0f000303c0c0f0f00ccf00032
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 726387437
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf380f33ff40c133f433230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 729587437
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc83ce3ff40c133f40323cf3ff030f3f3000c3c30f3c0301
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 732787437
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce03ccffd0304cfd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 742387437
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe03cc3320ff8ffef3f4ffdfff00c133f7ffd
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 745587437
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe03ccffd0304cfd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 758387437
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc83fe33f40c10f04ffd30f03f0ffc3f3000c3c30f3c0f3c
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 761587437
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff80f33ff43c133f43323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 764787437
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffc3cf3f3c33f3ff030f3f3000c3c30f3c3c3c
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30ff8ffefffbffd0ccbcfd0304cfd3ff43f2
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 8387195437
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3cf3ff40c133f433230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 9667195437
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0cc80f33ff40c133f40323cf3ff030f3f3000c3c30f3c0301
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 10947195437
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30f3cffd0304cfd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 21187195437
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0cc80f333f40c10f04ffd30f03f0ffc3f3000c3c30f3c0f3c
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 22467195437
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3ff3ff43c133f43323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 710243457
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c01fc073f030f0f3c03c30f000c3030ccc03f0
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0e0c38f0e3f07fc13307cc10f04332
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1993443457
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf01fc043013007c01cc04f3c0004c3c00c003c0cf3001
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c30e0038c0e3c38c320ccbcc1c304cc100c8f32
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 4553443457
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc07f01000700100c0c3c3cf3c01
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c30e3c380f33cc800e00c8c320cc8c0e
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 8393443457
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f007301fc04f3c00c033030f3001
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf32f304c320cc8c0e
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 9673443457
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c07301fc0700100c0c3c3cf3c01
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cc332f30403230c8f32
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 10953443457
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c3c3cf3c01
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf32f304c320cc8c0e
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 14793443457
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c3c3cf3c01
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03ccf32f304c320cc8c0e
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 17353443457
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c3c3cf3c01
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03ccf32f304c320cc8c0e
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 21193443457
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307301fc040c13cf300100c03f030f3c01
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e3c380f330c83320f073c1ff04f32
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 22473443457
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f0103070c1c007c0100c0c3c3cf3301
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3038f0e03cc332cf07fc130c8f32
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 716651457
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00d00304f0c1fc304f0fc000c3c0300ccf3f0fc
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3033cc33f33cfccf30e303cbc0f20cc3bf30e
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 716699457
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0df307f01030400d0007f3cf3f3c3c00c0c3c3cf3c01
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff0e03cfcf3f03b0f2303833200cb032ccc8f0e
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 716779457
noncomputable def c849tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf007cfcfff0f3c00c0c3cf0f3f3c
noncomputable def c849tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f7fc10307cc10f07c3d
noncomputable def c849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c849tll c849tlr
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f33c3bf0e33ccc0ec3cb3f20cc8ffdfff7032cccbc0e
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tll_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tll.values = true := by
  decide +kernel
theorem c849tlr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tlr.values = true := by
  decide +kernel
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c849tll c849tlr (by decide +kernel) c849tll_closed c849tlr_closed
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 719851457
noncomputable def c850tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33c0c004333ccccf0f33c000f3003c000c03030cc0c3303c
noncomputable def c850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc8c0cdf03340332fc30400cd0030700c13c30700cd
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c850tll c850tlr
noncomputable def c850trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf330e3cc3bf30e0c03b300ef0cc8000ec0038330e
noncomputable def c850trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3c33ccccf3303cfc0f3033cfccf3
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c850t⟩
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tll.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlr.values = true := by
  decide +kernel
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trl.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trr.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 719859457
noncomputable def c851tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c004f33cfccf00001cc0f0333c000c330300c0f3333c
noncomputable def c851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc80032c00c80332c0034c0cdc0304f0c1fc307c0cd
noncomputable def c851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c851tll c851tlr
noncomputable def c851trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cff30e300cc00f30cc3b330ef0cc8300ecc038f30e
noncomputable def c851trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccccf3f03cc0cf3c33cfccf3
noncomputable def c851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c851trl c851trr
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c851t⟩
theorem c851tll_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tll.values = true := by
  decide +kernel
theorem c851tlr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tlr.values = true := by
  decide +kernel
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c851tll c851tlr (by decide +kernel) c851tll_closed c851tlr_closed
theorem c851trl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851trl.values = true := by
  decide +kernel
theorem c851trr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851trr.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c851trl c851trr (by decide +kernel) c851trl_closed c851trr_closed
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 719867457
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x304f33cfccf0f001cc0f0333c000c03030cc0c3333c
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332f03340332c0ccb00cd3c307f0c100334c0cd
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ccf30efcc380033cc038330e0003b000e0c03b330e
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccccf3f03cc0cf3c33cfccf3
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 719891457
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3040cc1cccf0f001003073330cc0f00330000c330300ccc0333c
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccccf3ccc38c033303cc300ecc038cccd303340ccd00cc8330e
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 719947457
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ccc033303cc330e0c03b300eccc38c0fd00304f0c10ccf00030cc0c3303c3c0040332
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 719971457
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf33ff0cc0f0333cccfc00ff0000c330300cfc03ff0
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0400c13c304f3c10fff33ffccc3f033fcccff0f001
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038fffd00cc80f323cff40ffd3c0f4c0fd3c3f4cffd
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3303cc0cf330fcf3f0e0cc3b330e0fc38c033
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 726243457
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e0cc80c1f30400e3c04c01f004c3c00c003c3cf3f01
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 729451457
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc332f30400d303bc01fc04c3c00c03303cf00c1
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 729459457
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e00cbcc10034332fc07c010c04f3c00c0c3c00040c1
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 729467457
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc3320034032303bf010304f3c00c0c3cf007cc1
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 729491457
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f30034332303bf010304f3c00c0c3cf007cc1
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 729499457
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380f30cc800d00c8c0e0307c01fc04f3c00c0c3c0007cc1
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 729507457
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc3320034032303bf010304f3c00c0c3cf007cc1
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 729515457
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3cf007f0133c0ff000c0c303cc0c3c
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0e00cc3330f34332ff0400d0334c0e
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 729531457
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e03f7cc100f4332fc04f3cf004f3000c0c3030f00c1
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 729539457
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07c013c0400100c0c3c3cf0c01
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c38332f30403d00c800e
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 729571457
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e00f43c1ff043320307c01fc04c3c00c00f03cf3cc1
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 729579457
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f300f4332303bf010304f3c00c0c3cf007cc1
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 729587457
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfc040c1f304cfc00c0c3c3cf3c01
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c38cce03cc0f20cf7f3d0cc8c0e
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 729595457
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f300f4332303bf010304f3c00c0c3cf007cc1
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 732643457
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc00e00c8332303bf010304f3c00c0c3cf007cc1
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 2015843457
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003cc0ef3043323c3bc01fc04c3c00c03303cf00c1
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 3295843457
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c380f30ccbcc100c8c0efc07c010c04f3c00c0c3c00040c1
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 4575843457
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003cc0e00c83323c3bf010304f3c00c0c3cf007cc1
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 8415843457
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f0cc8c0e3c3bf010304f3c00c0c3cf007cc1
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 9695843457
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc00f30380320cc8f0e0307c01fc04f3c00c0c3c0007cc1
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 10975843457
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003cc0e00c83323c3bf010304f3c00c0c3cf007cc1
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 17375843457
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc03f30383323cc8f0ef307f010304f3c00c0c3cf004c32
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 21215843457
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380f30cc83c1ff04c0e0307c01fc04c3c00c00f03cf3cc1
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 22495843457
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f0cc8c0e3c3bf010304f3c00c0c3cf007cc1
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 25055843457
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f0cc8c0e3c3bf010304f3c00c0c3cf007cc1
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 742251457
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f300fccccf0f33cfccf0f0f0fc3c030f0000c0c030cc3c0333c
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f34c3cd0c037300d00f3730c13c30700c1f03f000c10c307f0c1
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfbc33ef0cc8033ec0cf80332c0cc8f3cd0cf3733cdfcf34c332
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cfccf30f3cf3cf3033cf0cf3cccf8f33efccf8ccf3
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 742259457
noncomputable def c882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0040001c0004f33c0ccf3333cfccf0f03c0c0f3303c3c3c000303c0c3f030fc3c3f03c
noncomputable def c882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf34f0cd0c33730cdfc334c0cd30037c00dfc30400c1c0304f0c1c0037c0cd
noncomputable def c882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c882tll c882tlr
noncomputable def c882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfb333e3ccfbf03ecc0f8f03e0ccfbc332c0cc8c332f00c80032c00c8c03200cc8303e
noncomputable def c882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3fc3cf30f33c3cfc0f3c03ccc0f30c3cc0cf3
noncomputable def c882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c882trl c882trr
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c882t⟩
theorem c882tll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tll.values = true := by
  decide +kernel
theorem c882tlr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlr.values = true := by
  decide +kernel
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c882tll c882tlr (by decide +kernel) c882tll_closed c882tlr_closed
theorem c882trl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trl.values = true := by
  decide +kernel
theorem c882trr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trr.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c882trl c882trr (by decide +kernel) c882trl_closed c882trr_closed
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 742291457
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c01fc0433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f30cc8c3e0cf8ccd0f34fc13307cc1ff04fcd
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 742299457
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04f3c0007c01f3c3ff000c3c30fcc0c3c
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33230f8f3e3334fcdf307fc10c34032
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 742307457
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c01fc07ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3e0cf8f3e0f34fcdf307fc13334332
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 742347457
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304f3cfcf3c01f3c0c3c00c3c30fcc3c3c
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe03cfc3e3cfbf3efff433233f7cfd3ff4c3e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 742371457
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0130f0f3c0ff3cf000c3c30fcc3ff0
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf8cfd0307cc1ff04ffd
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 742379457
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3cf007f01f3c3ff000c3c30fcc0c3c
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf83fd0f07fc133f4ffd
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 742387457
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307ffc33f3cfc3ff3c01
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbffd0ccbcfdf0f7f3d33f4ffd
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffefffbcfe3cfbf3e33f83fe
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 745443457
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cfcc10cc8c3ef007f0100c0c3c3cf00c1
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 4588643457
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f0103070c13cf3f3c00c0c3cf0f3c01
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33cbcf200f8f32f0c8332cccbf32
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c891tll c891tlr
noncomputable def c891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f303fb0fe03ccf3ef0f833eccfbf3e
noncomputable def c891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff3cc0cfc33fccf
noncomputable def c891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c891trl c891trr
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891trl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891trl.values = true := by
  decide +kernel
theorem c891trr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891trr.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c891trl c891trr (by decide +kernel) c891trl_closed c891trr_closed
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 8428643457
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc1f0cbcc10304cc13f04f3cf004c3c00c03300cf3f01
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3cf80f3333fff230fbcf2fcc8cf23fc833e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 10988643457
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332fccbcc1ff07c32f007f0100c0c3c3cf00c1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3333c3cf30f833ef3c8ff2ffc8f3e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 17388643457
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbcc1f0c8332f007f0100c0c3c3cf00c1
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffcfbcfe30fbc3e3cf80f3
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 23788643457
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffc8332ff07c32fccbf010304f3c00c0c3cf007cc1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80f3f3ffcfe0ffbf3ef0f8f3e33f8ffe
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 751851457
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc33400c1cc007f0013c307c03cfc0f3f030000c0f030300f0333c
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cc0cf3cccfb3033fc0ccf03efc0f8c03efc3340332f00f8333e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 751859457
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400c13c307c00d0ccf30001000c3f030fc0f3f001
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3fc0ccf0f3fc3cff03ef00c803323c0f8333e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 751867457
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c33400c13c30430cdfc0f0333c000c0f030fc0c3f001
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3033cf333ecc0cff0333c0fbf03e00cc8c03ef00f8333e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 751891457
noncomputable def c899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3c0cf3cf000c3c30fcc3ff0
noncomputable def c899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc13307cc13f07f01f3f3ffcf0040c1
noncomputable def c899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c899tll c899tlr
noncomputable def c899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc8c3ef0f8fcdfc34ccdf337fcd
noncomputable def c899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfbc33fccccf3
noncomputable def c899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c899trl c899trr
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tll_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tll.values = true := by
  decide +kernel
theorem c899tlr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tlr.values = true := by
  decide +kernel
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c899tll c899tlr (by decide +kernel) c899tll_closed c899tlr_closed
theorem c899trl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899trl.values = true := by
  decide +kernel
theorem c899trr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899trr.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c899trl c899trr (by decide +kernel) c899trl_closed c899trr_closed
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 751899457
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df307fc10037f01fff0001f0040c1
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f37fcd00c8ccd0c34f0dfc37ccd
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3cfc33f0f8f3efcfbf33
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 751907457
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cc1ff07f01f3f3ffcf0040c1
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c901tll c901tlr
noncomputable def c901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbfcd3337ccd3f34332
noncomputable def c901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfbc33fccccf3
noncomputable def c901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c901trl c901trr
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901trl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901trl.values = true := by
  decide +kernel
theorem c901trr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901trr.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c901trl c901trr (by decide +kernel) c901trl_closed c901trr_closed
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 751947457
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cff0333c3cff03e00cc8f03e0ccf8f0fd00304f0c10ccf00030fc0c3f03cfc007f0fd
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 751971457
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04ffc33f3cfc0ff3ffc
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdfff4cfdff07c3dfcf7cfd
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3cfc33f0f8f3efcfbf33
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 751979457
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff07cc10f07f01f3f3ffcf0040c1
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c904tll c904tlr
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc0f3f3cfc333cfbf3efcccc3efff43320ff7f3d33f7cfd3ff7c3e
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 758251457
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c13cf00fcf0070f0cfc333000c303003c0c3c
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cc33230f833eff04c0df3043c13f04f0d
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 758267457
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0307c01fc07cc133f3f3c03f3c3c00c0c3c3cf3cfc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff3e03cfcf3f0fb0f230f8332fc37032ccc8f3e
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 758291457
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04c01f004f0130f0f3c00c00f000f00fc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03e30f8f3e3034f0df3043c1ff04332
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 758299457
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc040fc00c0c3c3cf0001
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80320034c0d3c34332
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 758307457
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f010304f3c00c00f030f00fc
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8332ff04c0d3c3403e
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 758331457
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f3f00fc33f3c013cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80f3f0f833230f8f3e3ff4cfdf3f4f3d30f7c3dfcf7ffd
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 758339457
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8c3d3cf4c3e0307c01fc04f3c00c0c3c03f3cc1
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 758371457
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8c3d3cf4c3e0307c01fc04f3c00c0c3c03f3cc1
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 758379457
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f0103040fc00c0c3c3cf3c01
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80fdff04c3d3cf4332
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 758387457
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f010304f3c00c03f030f00fc
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3e03f8332ff04c3d3cf4c3e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 761451457
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013007c013c0433c00c003c30f0f3c
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f833e3cf83323307cc1033403e
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 761459457
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304301fc0400100c0c3c3cf3c01
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8032003430d0334332
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 761467457
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f330f833200f833ef307f010304f3c00c0c3cf0040cd
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 761491457
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc332f3040cd30fbc01fc04c3c00c03303cf00c1
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 761499457
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc80cd00c8c3e0304301fc04f3c00c0c3cf007cc1
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 761507457
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f3033433230fbf010304f3c00c0c3cf007cc1
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 761515457
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04c3c00c0cf03fc0f3c
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3e0ccc332ff040cd0f34c3e
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 761531457
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbf010304f3c00c0c3cf007cc1
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 761539457
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8f3d03f4c3ef307f010304f3c00c0c3cf004c3d
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 761547457
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbf010304f3c00c0c3cf007cc1
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 761571457
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e03f43c1ff043320307c01fc04c3c00c03f03cf3cc1
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 761579457
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30ccbfc103f4c3ef307f010304f3c00c0c3cf0043c1
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 761587457
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3d0307cc1ff04ffcf004f3c00c0c3c33f3f01
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0cc83f2f3f43fdfff4c3e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 764659457
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x3540ca793493634d43d961003610547800d029000003100493400ca1124d29350f5e95b8e15c8650d88570d95b8e15c3650d085700000003000090c4347002533cd1c7a50d88572195b8e15c
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0xa4cf260000c41c0800133c70271e8db723658586dc8d51e8db723658636dc8d51e61b7235e71b8de6d85c6e379b5e70361e6d71e003618658400d86185c0d879b5c7986dc8d
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 57205644877) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x51e61b8e5a195b8db8624d61b8e58d95b8db867a50d86e1a194361b867a56e36e1a171b8d77a3546e35de9e71b8d77a79c0d85de80243293360096e34cd8d5034177a85c0d85de8d94361b86
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x258635e57351e8d795cdc7a35e57371e61795cc93635e55351e61795ce58585e5730003c7240e58636e396000107240d47a36e39696161b8e5893636e39671e8db8e5893505e553
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122297967510) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 37015334) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x6e38db61b0d88d32930d04cf0ca0c4003000), (unpackWindows 12 2 6 0x8657a536596171e51e85c79c35424d009000), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 57205644877) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122297967510) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 37015334) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 764691457
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07f010307cc133f0ffc00c0c3c3cf3c01
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e03f80f30cc83f2fc37ccdff34c3e
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 764699457
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3037cc1fc040c1ff04ffc0004f3c00c0c3c33f3c01
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f330f8f3e03f80320ccbccd3c37f0dff343f2
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 764707457
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07f010307cc133f0ffc00c0c3c3cf3c01
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e03f80f30cc83f2fc37ccdff34c3e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 764731457
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0307cc1ff07c01f3f0ffcfff3f01
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc8c3ef0fbffd33f7cfd3ff4332
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cc3fe03f8cfef3f8ffe
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 764739457
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7ffdf0f7cc1ff07f3dfc04ffcf004f3c00c0c3c33f00c1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccffef3f83fefffbf3e03fbc3e0fc8c3e3cf8cfe
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 764747457
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03e00fc80ff23fff4fcfd3cff403323f30400c13c30433fc000c0333c0fff0f0fd
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3ffff80cf30fffbf3fe03ff8fffe0cff8fcfeff3fbf0fefccf8f0fe033f8f3fe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 764771457
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07f010307cc133f0ffc00c0c3c3cf3c01
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e03f80f30cc83f2fcf7cfdfff4c3e
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 764779457
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff07c3d0307cc10f04ffcf004f3c00c0c3c33f3f01
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f330f8f3e03fbffd0cc83fd33f7cfd3ff43f2
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 764787457
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3d0307cc1ff04ffcf004f3c00c0c3c33f3f01
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccfe0ff8ffe30f8f3efff43320fc80fe
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 2047843457
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013007c013c0433c00c003c30f0f3c
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e03cc03e3307cc10cc8c3e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 4607843457
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cf803e30f8f3ef307f010304f3c00c0c3cf004332
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 8447843457
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3ef3043323cfbc01fc04c3c00c03303cf00c1
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 9727843457
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f80320cc8f3e0304301fc04f3c00c0c3cf007cc1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 11007843457
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 14847843457
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 17407843457
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 21247843457
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80f30cc83c1ff04c3e0307c01fc04c3c00c03f03cf3cc1
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 22527843457
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30fbfc10cc8f3ef307f010304f3c00c0c3cf0043c1
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1993443477
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cf333c3cf0c3c00c003cc0f3c3c
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c80c1c3f3001cc070c1
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c380f3c3cfcf23ccbf3233c8c0e
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 2015843477
noncomputable def c948tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf0f033cccf303c00c033000f0c3c
noncomputable def c948tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f0c8332cccb0c103f30fc0304c32
noncomputable def c948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c948tll c948tlr
noncomputable def c948trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cccf3f3ccf0e33cbcf230380f3
noncomputable def c948trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c948trl c948trr
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tll_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tll.values = true := by
  decide +kernel
theorem c948tlr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tlr.values = true := by
  decide +kernel
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c948tll c948tlr (by decide +kernel) c948tll_closed c948tlr_closed
theorem c948trl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trl.values = true := by
  decide +kernel
theorem c948trr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trr.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c948trl c948trr (by decide +kernel) c948trl_closed c948trr_closed
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 2025443477
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f333c3cf3f3c30f3c3c00c003cc0f033c
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320ccb0c1f007f010307cc1
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33cfbf3e03ccc3efcc8cf2f3cbc3e
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff3cc0cfc33fccf
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c950M : Machine 4 := unpackMachine4 3267051477
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ccb033230cc8303230337c0cd00ccb00c1fccf000c1cccf00030c00f0333c3ccf0000d
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cfc033ffcf30033c33cfcf3cfccf30f3cf0cf3fc3c80cf3333ccfcf3
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 3267059477
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cb0cd00c830d003700dcc340c100043013cf003030f3c3cfcf30c1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcfc33fcf3033cccfc3cfcf203ccf320ccb332fcc8cf3
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 3267075477
noncomputable def c952tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04f3cfcf000133c0c3c00c0c303cc3c3c
noncomputable def c952tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd0f373cd0c3730dc30400dc0340cd
noncomputable def c952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c952tll c952tlr
noncomputable def c952trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0330ccc0f33ccbf32f0c8332cccbcf2
noncomputable def c952trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0cff3cc00f0c3f0cf
noncomputable def c952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c952trl c952trr
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tll_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tll.values = true := by
  decide +kernel
theorem c952tlr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tlr.values = true := by
  decide +kernel
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c952tll c952tlr (by decide +kernel) c952tll_closed c952tlr_closed
theorem c952trl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952trl.values = true := by
  decide +kernel
theorem c952trr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952trr.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c952trl c952trr (by decide +kernel) c952trl_closed c952trr_closed
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 3267091477
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d3cf00c1c034f3000c0c300cc0c3c
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333ff32c337c320ccbcf2
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 3267107477
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830dcc370cd030400d00c0c3c3cf300d
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333ff32f0c83323ccbcf2
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 3267115477
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333700d03043c1cc37ff030f3f3000c3c30f3c0f3c
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3ccc0f30c3fcf2ffc83323f37c32fcc8c33
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 3267131477
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cfcc33c33cf033cc03323c3c830cf303f400c1300f7303c000c330300ccf0f032
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 3267155477
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33010304f3cfcf3001f3c0c3c00c3c30fcc3c3c
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcfd3ff7ffdccf70fd00f703d0cf4cfd
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c957tll c957tlr
noncomputable def c957trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf3303cf0f3fccbcf20ccb3323cc8c33
noncomputable def c957trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffc3c0cf303fc0f3c3f0cf
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trl.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trr.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 3267171477
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf40c10f0703d3fc0c3c00c0cf00fc0f3c
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff203ccccf0ccbf320ff73fdf0cbcf2
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 4569443477
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323c040c100c800100c0c3c3cf0c01
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc3380f3333f00efccbcf2003b30e
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 4601443477
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323f07c320cc80c100c0c3c3cf0cc1
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcff80f3333f33effcb03e0cfb0fe
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 5827051477
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13ccf3f33c00304333c000c03030000f3333c
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbc3323c3cb0332c0334303200cc8c332
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf3ccfcf3ff3cfccf3033cf0cf3333cc3cf3
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc0cf0033f00cf3033c33cf
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 5827059477
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04f3cfcf000133c0c3c00c0c303cc3c3c
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb3cd00cb03203370cdc30400d0c343cd
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c962tll c962tlr
noncomputable def c962trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3f3c8033ccc8f32fcc8333
noncomputable def c962trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0cfc03c30fcc3f0cf
noncomputable def c962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c962trl c962trr
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962trl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962trl.values = true := by
  decide +kernel
theorem c962trr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962trr.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c962trl c962trr (by decide +kernel) c962trl_closed c962trr_closed
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 5827075477
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f0f0f3cfcf0cf000c0c303cc0c3c
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccb3cd03370cd0f37c32
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3f3cc0f3f3c80330ccf0f3
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3f0cf0c3f30f033cccf
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 5827091477
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x184cb0000d56a00025a7e08ce9c61369f8233a0000000c41c08024e0da7e06161338369f818402570000d1120000000031005339800369f307184c00da2df000090031171c0000000000c0183090000030024e6000da7cc0e60c0000da25
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x71a7e0623dc61c69f8188f01c60369f4e0d84ce0000d8570002400d1397d87180da7d38301c61f823713dc61300354e2f009380003611d339800000c0f000003107240c939800000c0f00001f823709d87187e08dc4f
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 252939213998339) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x69f80369f0036800c40000c0000), (unpackWindows 12 3 6 0x71870001c61c6007184ce6093987184d84ce00938e60c000240000), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 252939213998339) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 5827107477
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cbc3323c3cb0332c0334033230ccb00c1fccf000c1cccf000300c0c0333c3ccf000cd
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cf3f3cc3cf3cf3ccccf3033cf0cf3f33cffcf3
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 5827131477
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13ccf3f33c00304333c000c030300c0f3333c
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cc8f0f2fc3cb0332c03f4f03200cc8c332
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fcf3ccfcf3ff3cfccf3033cf0cf3333cc3cf3
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 5827155477
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f3cfcf00c133c0c3c00c0c303cc3c3c
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2ccc8f32fccbc32c3f43fdcff4332
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33cfcf3003c0f3c0cc333cccf0f3
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0cf0c3f30f3c3f0cf
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 5827179477
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29050003ba56514000ee97bde8ef89ec4f7a3be27b19de8ef89ec0000000c80409e8ef89ec4b3a3be27b28a48000180000000006020a4800018000120192673ace8ef89ec
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19d980777e2ef6601ddf8bbd60ef8dd24f583be37499d60ef8dd24f6601ddf892ca0ef8dc2eb283be370800000643824b2801df0a7aca0077c290266000de480960ef8dd2
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737314761769) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x960003a3f4f5801de8fd9dedf1beb3eb3b7c6facd3dedf1beb3ef7b7c6facc004df1beb3027b7c6facd948000050f6514000120c0000c874834b28000143d2cedf1beb3
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bd65f1bed3eb28000e17d3d65f1bed3ef7a3bbd93c0965f1bed367597c6fb4face8eef64f4f7a3bbd93c09e8eef64fef5801de8fc004806f64f4b3a3bbd93d9de8eef64f
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1775432596031) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818840724611) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xef800ee01900018000), (unpackWindows 17 3 5 0x77bd677a9ef7acea59d027bd6512ca3290ef58ceb13d6012c651548280048000), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737314761769) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1775432596031) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818840724611) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 8387043477
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c1f0c833c00c033030f0f3c
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 9667051477
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333fcf20ccbf32ffc830d03043c130f003003c03f03cf3c32
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 9667059477
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c83c10c34f3c00c0c3c0304332
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 9667091477
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc30df0c8f3c00c0c3c0304332
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 9667099477
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3c8332fccbff200c80c10c34f3c00c0c3c0007c32
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 9667107477
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c830d00c8f3c00c0c3c0304332
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 9667115477
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f3c030430d33c0ff000c0c303cc0c3c
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c33303ccccff3cbff2f0c8332fcc8033
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 9667147477
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320cf4032f0c830100c0c3c3cf00c1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 9667171477
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3c8332fccbff20cf40c10f04c3c00c00f03cf3c32
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 9667179477
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc33df0c8f3c00c0c3c0304332
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 9667195477
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc33df0c8f3c00c0c3c0304332
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 10953443477
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80f30cc83c1f0c8f3c00c0c3c0307f32
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 10966243477
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30ef3cbff203cfc320cc8f3c00c0c3c0307f32
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 10969443477
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccfffcbf32f3c830ef0c80c100c8f3c00c0c3c0004332
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 10985443477
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccfffcbf32f3c833ef0c8cc13f04f3c00c0c3c0304332
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 10998243477
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccfffcbf32f3c833ef0c80c10f04c3c00c00f03cf0332
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 11001443477
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c33ef3cbff203cfc320cc8f3c00c0c3c0307f32
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 12227059477
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd0c3430103043c130f0f3c00c0c303cc0001
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c03303cc30ffccbcf200cbc320ccbff2
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 12227075477
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203040cdf0c8c3c00c0c303cc0f3c
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c0f3f3cbff200cc00f
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 12227091477
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf00c10334f3000c0c300cc0c3c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 12227099477
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c040c10334c3c00c0c303cc0f3c
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff20ccbf32f3c8033
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 12227107477
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80c10334c3c00c0c303cc0f3c
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 12227115477
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34f3c03040cd33c0ff000c0c303cc0c3c
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f30c3cccfffc80330ccbf32f3c8333
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 12227131477
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80c103f4c3c00c0c303cc0f3c
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 12227155477
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80fdf0c833230f0f3c00c0c303cc00c1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00fffc803303ccc0f
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 12227171477
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3cf00c10f043f000c0c303cc0c3c
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff20ccbf32f3c8033
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 12227179477
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203043c103f4c3c00c0c303cc0f3c
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 14793443477
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32cc040c1c307f3cf3f3c3c00c0c3c3cf3001
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0ff33ffcfff03bf0e3ccbf32f3c80f3
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 14825443477
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0cbc01fc040c13cf3f3c00c0c3cf0f3cfc
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0f333ffcfff0f8f3efccbcf230fbf3e
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 16067059477
noncomputable def c998tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c04f3c00c0c3cf0f3f3c
noncomputable def c998tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334f0dfc37c0dc30700d303730d
noncomputable def c998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c998tll c998tlr
noncomputable def c998trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ccbf32f3c8332c0c8c32f0cb332
noncomputable def c998trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fff0ff33cfcf303fccff
noncomputable def c998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c998trl c998trr
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tll_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tll.values = true := by
  decide +kernel
theorem c998tlr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tlr.values = true := by
  decide +kernel
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c998tll c998tlr (by decide +kernel) c998tll_closed c998tlr_closed
theorem c998trl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998trl.values = true := by
  decide +kernel
theorem c998trr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998trr.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c998trl c998trr (by decide +kernel) c998trl_closed c998trr_closed
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 16067091477
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3c8332fcc80f3f337c0dfc34f3c00c0c3c0307c32
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 16067099477
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0034c0df03400100c0c3c3cf00c1
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3c80f333fc332f334032f0cbf32
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 16067131477
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3c3fff0ff3c3cbf03200cc80cf33c3f400c1fc0f7f03c000c3f0300ccf3f0fd
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 16067179477
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7f3d33f7cfd03043c100c0c3c3cf3c3d
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffffc80f333fff32fff7c320ccbcf2
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 16067195477
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3c8332fcc80f3f3f7c3dfcf4f3c00c0c3c0307c32
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 18627051477
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3323c337f0cdcc0c8333c000c3f030f00f000c1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fff03fcf0ff0cfff303f3c0cff033033cff03f
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 18627059477
noncomputable def c1005tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3010304f3cfcf0001f3c0c3c00c3c30fcc3c3c
noncomputable def c1005tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbccd3f37fcdcc370cd003700d0c34ccd
noncomputable def c1005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1005tll c1005tlr
noncomputable def c1005trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cfc33fccc0f33ccbf32f0c8332cccbcf2
noncomputable def c1005trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffcfc0ff30ffc3f3cff0ff
noncomputable def c1005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1005trl c1005trr
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005tll_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tll.values = true := by
  decide +kernel
theorem c1005tlr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tlr.values = true := by
  decide +kernel
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1005tll c1005tlr (by decide +kernel) c1005tll_closed c1005tlr_closed
theorem c1005trl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trl.values = true := by
  decide +kernel
theorem c1005trr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trr.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1005trl c1005trr (by decide +kernel) c1005trl_closed c1005trr_closed
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 18627075477
noncomputable def c1006tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1006tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2ccc8f32fccbc32f334fcdff34332
noncomputable def c1006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1006tll c1006tlr
noncomputable def c1006trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33cfcf3c0fc0f3f0ccf33fccf0f3
noncomputable def c1006trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc0ffccfcf3ffcff0ff
noncomputable def c1006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1006trl c1006trr
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006tll_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tll.values = true := by
  decide +kernel
theorem c1006tlr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tlr.values = true := by
  decide +kernel
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1006tll c1006tlr (by decide +kernel) c1006tll_closed c1006tlr_closed
theorem c1006trl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006trl.values = true := by
  decide +kernel
theorem c1006trr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006trr.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1006trl c1006trr (by decide +kernel) c1006trl_closed c1006trr_closed
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 18627091477
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33200304f0cdfc334f33c000c3f0300ccf3f33c
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fffc3fc33ff3cffff03ffc3cbf033033ccf0ff
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 18627099477
noncomputable def c1008tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6de7ad6a3a1b79c71a8e86de78d6a3a0004eb04a9c00000000602eb4800018000120192a71b798f1a8e8
noncomputable def c1008tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b6f8d47134004c71ad3500138d6b4d40006b5ac250001ad60805b758003c2500018d6b0952db8078d2d
noncomputable def c1008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1008tll c1008tlr
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4b6fad6a78c004eb0f6d74b6f8d6a78c096eb58bbf4b6e000163c0968003bbf001201bdb5c0000c87483026bad61e49b7580004830001ac10e08096ea38d5d025a3c6b5740000064382026a000de480006087483
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1295984696397) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6b5ac6b51c6878d6b58d47001e35a8e351d60801900018000), (unpackWindows 5 3 5 0x25b7025adbac0048000), c1008t⟩
theorem c1008tll_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tll.values = true := by
  decide +kernel
theorem c1008tlr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tlr.values = true := by
  decide +kernel
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1008tll c1008tlr (by decide +kernel) c1008tll_closed c1008tlr_closed
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1295984696397) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 18627115477
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cbf0cdfc0c803320ccf000c1000c3f030fc0f0f0cd
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff33f3c3fff0fffc0fc333f3c3cff0f3033ccf33f
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 18627131477
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcf0fffc3fc0cf33c3cbf033fc0fff0323c3f7f0fd0ccf00030fc0c3f03c003040332
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 18627155477
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfdfcf00c1f3f4c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff3303cfcf20ccbf32f0cfcf3
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 18627179477
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffd0fff4fffdfcff433fd3cff40ffd3c3f400c103f04333c000c3f0300fcf3f0fd
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3fffc0fff033033ccf3f203cc8f0f23ffc8f0ff
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 18627195477
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffcf0ff033cff03ffc3fcf0f2fc3f40332003040030fc0c0333c3c3f7f033
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 21196643477
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff0cffcf0ff303fc30ff00ffcfccf3333c3ccf3303c000c0303c0ccf003fc
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc8f0f2c0cc8f03200cc8c332000c800c1c0304fffc0fff33ffcffff30032
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccf3cefcf3b00f30cf3830cecc338c0cec0038c00ef033b33ce
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc33ff0c3ff30ffccfff3cf33f3cfccf3c33ccccf30f3cffcf3
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 21206243477
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c10f07c320cf0f3c00c03f030f03fc
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0f333fc3ffffc8cce33cbcf23fc8fce
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 21212643477
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8032f0c83fc00c0c3c3cf00c1
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcccef3cbff20c38fce
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 21215843477
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c1f0c8f3c00c00f030f03fc
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fcfcef3cbff233380f3
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 21228643477
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80c1f0c83320ff0ffc00c0c3c3cf3ffc
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0f333ffcfff3f8ffef0fbf3e33fbffe
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 21238243477
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff33fbcf2ffc8ffe0cc80c1f0c8f3c00c0c3c0ff3f32
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 21244643477
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2f0c8332fcc83fc3ff0f3c00c0c3c33f00c1
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe03cc3f3f3f83fef0fbf3e33f8ffe
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 21247843477
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c1f0c8f3c00c03f030f03fc
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef3cbff233f80f3
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 22467059477
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1003430d000430100c0c3c3cf00c1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffffc80f333fff3200cbc320ccbcf2
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 22467075477
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc0f3f3cbff203fc3320f37c32030403030f0f3c0f07f32
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 22467091477
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c80c10f34c3c00c03303cf0332
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 22467099477
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff200c80c10f34f3c00c0c3c0c07c32
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22467107477
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf203cc3cdf0c8f3c00c0c3c0304332
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 22467115477
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0f333ffff2fccbcf20ccfc3203043cd30f003033c0ff03cf0332
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 22467155477
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf203cc3fdf0c8f3c00c0c3c0304332
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 22467171477
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff20ff40c10f04c3c00c03f03cf3c32
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 22467179477
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c83c10ff4f3c00c0c3c0304332
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 23759843477
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c338f3ce3cfc80ff23ffc800c100cc833fc000c0333c0fff0f0f2
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfff0ffffc3ff0cffc0ffff00ffc0ff3ff380cf303fcc03ff
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 23766243477
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bcf2ffc80f30cc80c1f0c8c3c00c03303cf3f32
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 23769443477
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83cef0c80c100c8f3c00c0c3c0c04332
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 23791843477
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fef3cbff203cfc320cc8f3c00c0c3c0307f32
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 23798243477
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83fef0c80c10f04c3c00c03f03cf0332
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 23801443477
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ffbcf2ffc80f30cc83c1f0c8f3c00c0c3c0307f32
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 25071843477
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffe033ccf0f23c3f8f3fe0fff000c1000c0333c0cff00332
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3fffc0fcf0fffc3fff3ff
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 707051497
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x307f03c0ccf0c03c000c0f030fc0c3c03c
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff0333c3cc0332cc334f0cdfc3373033
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 707059497
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33c3cff0f300ccbf0cdf00cbf033f0037000100307f03c000c3f0300ccf0f0cd
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 713467497
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33c3cff0f3f003bc03200ccbf0333c337000100307f03c000c3f0300ccf3f0cd
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 716667497
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfc0f33c3ccf03300ccbc00efc0cff0cd00304f0cdfc0f00030fc0c3303c0ccf30032
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 719867497
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3340332c033700c100334f0cdfccf0333ccccf3f030000c03030fc0f000c1
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cf0cf3fc3cc0cf3f33cf0033fc0cfc00ef0cc8000e000ccf0f3
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 726267497
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337f3cf0f0f3c0307f30f3c3c3000c0c303cc0c3c
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfcf3c33bc33fccf00e0c383323f37fcd003b30e
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 729467497
noncomputable def c1044tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1f0f0f3cfcf3cf000c3c30fcc0c3c
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334c0df0340c1f004f01fc0400d
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1044tll c1044tlr
noncomputable def c1044trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b332003b0323f37fcd00c8332
noncomputable def c1044trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cfc33f03b30ec33bf33
noncomputable def c1044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1044trl c1044trr
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tll.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tlr.values = true := by
  decide +kernel
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044trl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044trl.values = true := by
  decide +kernel
theorem c1044trr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044trr.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1044trl c1044trr (by decide +kernel) c1044trl_closed c1044trr_closed
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 735867497
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f3cfc333ccff33cc3b0ceff34332c038c33
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 742267497
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0334f0cd0033400c1c030700cdcccf3f03c0ccf33030000c03030fc0c3f33c
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf3c33cff0f3033cfccf3fc0cf003ef00fbc33200ccb0332000f8f0f3
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 745467497
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3033cfc03efc3340332fc0cf300100307f03c000c3f0300ccf0f0cd
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 751867497
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33400c10c337f03c000c0f030fc0c0333c
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff0333c3cfc03efc3340332300fb3033
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 761467497
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf337f0cd03337fcc10f304fcc13c337f0c100304f0c10ccf00030fc0c3f03cfccf00cc1
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3033ccfcf33c3cff33efc0cff0f30ccf8c33ef0cfbc03eff334033200cf8f33e
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 767867497
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f3033cff03300ccbc03e3c3cc00c13c337f03c000c3f0300ccf3f0cd
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 1987075497
noncomputable def c1051tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf0f33c30cf3c33c0ccf3f03c00cf3f030000c300303c0f3033c
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3320ccc80332c0cc8c332f0304f0cd0030700c130307f0cd
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c1051tll c1051tlr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33cc3cf3033cf0cf3333cf30f33c3cff0333cccbf3320c3cff0f3
noncomputable def c1051trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccfff33fcccf0f33f3ccf0333f0ccf3f3cffcf3f003ccccf
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1051t⟩
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tll.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlr.values = true := by
  decide +kernel
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trl.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trr.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 4547075497
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cf0f3033cff03300cc8f033f03cff0cd00304f0cdfc0f00030fc0c3303c0ccf30032
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 8387075497
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337f3cf0f0f3c0307f30f3c3c3000c0c303cc0c3c
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3f0cf003f00f0c3ff3303cc3323f37fcdf0cfcf3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 21187075497
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00c10f07cfc3cf3f3c33f0ffc
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cc3320f34fcdff37c33
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ffcffc0fff0ff33ffcff0ff
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 707091497
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0cf3fc0cff0cd00cc8f0f300304f33cfccf3f03c000c3f0300ccf0f0cd
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 707099497
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9bd6000e894000328ca254cdf1a32340000000320100014650804004b28499c4cde3a32341337800058c00000000601eb4800018000120192671337b28c8d0
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x266000de4c099d1947939bd6000120c0000c874830001421d20c004b23464d00000190e08099d191a3d4cde01d18b40998e8ca3d001346519340003284382
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73976357) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc8d28ca0074a3231a319460e8c650801900018000), (unpackWindows 5 3 5 0x1334cdf37ac0048000), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73976357) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 719907497
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33200304f0cdfc337f03c000c3f030cc0f0333c
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3303cfc0f33c3ccf033ccc38f30efcc3bf033
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1058M : Machine 4 := unpackMachine4 726307497
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8aee01ce7a12db80739e800133d39b5009a8f4ecc4026b3d3b312b9b80039e80012e192a71358cf4e58c00120192a700004f4e180000000006022b480001804d6200016300004f4eca4
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b158003d254d7201cf5740000003201066f39ce7a2b9bce739e80001a70c806b9b8e739e88aef39ce7a12db8e739e8ae6e01ce7a22bb8e739e8066e39ce7a12dbce739e8
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110461663720) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26a39e9d980004e7a7664d6339e9cb800038643824d6201e9cb8004ce7a7364d7339cf574096ce73d5d003339cf57535c8e73d5d025a39cf57400c8e73d5dac5739cf5740000064382
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcce7abbb4d7339eaeeeb15ce7abbb003239eaeed35c8e7abbb025b39eaeed35c807abbbac5639eaeec09a8003893ac56000120c0000c87483026ba70e24c0968e7abbb
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41555568486) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960724016477) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf439e803d4e731ce601ce7a7386400c9a70c0018000), (unpackWindows 8 3 5 0x4d72006409aa6b1025b58ac0048000), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110461663720) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41555568486) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960724016477) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 729507497
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2663b32cf40998ed5b450000cb32c9400000032019bd6000ec9400056ccb254ce3665aac0004d99699c4ce201daac1337800058c00000000601eb4800018000120192671338dab6ab0
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x99b2cc8db02675b3236c09980037930000321d20c00032c748302663b3236c004d99664e00136ad9938000599638202675b56d1400000643824cde01d98ba6f58000483
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41258146629) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb56d665803b56d565aa3b56b6632cc1d9801900018000), (unpackWindows 5 3 5 0x1334cdf37ac0048000), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41258146629) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 732707497
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x262cc4ed540988ed3b5502633b4ed5400000032014c6b66626c131ae1989b08bd6000ec9531ada769b00013866227131a80769b00012019227000000001807ad20000601317800058c0013666227131ae2769b0
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x262cc32b8c0988eccae302633b32b8c00033074838bd6000120c0000c874830262000de4c004e27664602623b330f8004da766460000cc33098000599838200018660e080004eccc264c5e01d98b8004d998646
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x30cc5998c4ed69d803b33139da63b4d9864ecc1d9801900018000), (unpackWindows 5 3 5 0x1314c5f17ac0048000), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 745507497
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cff0333c3ccf33e00cc8333efccf8f0cd3c307f0c10ccf00030fc0c3f03c00307f0cd
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 751907497
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33c3cff0f3fccf8333e3ccfbf033fc33400c13c337f03c000c3f0300ccf00332
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 761507497
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf334fccd3c337f0cd03337f33c00307f03c000c3f0300ccf00cc1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3ccf0f3fc3cc0cf33ccfbf33e00cc8033e0ccfbf033
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 4547115497
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc8c0f23c337f0cdf00c8f0fcfc3f3f03c000c3f0300ccf000c1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3ff3f3fc03c330f033cc33f3fc0ccf0f3fc3ccf3f3
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 8387115497
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0304ccdf3f0f3cfcf3ffc30f3ff000f3f3000c3c30f3c3c3c
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0c3fff3f03cf0f03ccf33fcccc33ff34332f0cfcf3
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 9667115497
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d00040c1fcf3cfcfff000d
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333fccc33200cfc333f37fcd3337ccd0f34032
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf303fc0ff3cfff3003c30f
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 21187115497
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc0307cfcfcf00fc33f0ffc
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1067tll c1067tlr
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffcf3fccc0f30ccbccd3f37fcdf0cfff3
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 22467115497
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340c10337cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33fffcfc3f3cfc0f30ccff330cc83cd3f37fcdf0cfcf3
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 707131497
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3033cff0fd00ccbf0330ccf000c1000c3f030fc0f0f0fd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 716739497
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400c1fc0f4333c000c3f030fc0f3f001
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf0f3fc3cff00ef00c803323c03bf033
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 719939497
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f7c0fd00307303dfc0f4333c3c007f030000c33030fc0f3f001
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3033ccc033f00cff033cc038f00efc3f403320c03bf00e
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 726339497
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df307c3dfc07f3cf0040c1f0f003c30f3f3000c3c30f3c0f3c
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf33cccc33f0cff333c38c0ef03bffdf3f4ffd0ccbf0e
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 729539497
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3c3c3cf3cf000c3c30fcc0c3c
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cc100f7f013007c013c040c1
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1073tll c1073tlr
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3303cff0ef038f0ef0cc00e00c83323ff7f3d33f7cfdfff4c0e
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 732739497
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7f3d0307c01fc07cc13cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf3f0ccf0efc3bf333038332003bffdf3f4ffd00cbc0e
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 742339497
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc1f0f7f01fcf3c010304c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc333cfbf3efccc33230f8ffd33f7cfdfff7c3e
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 745539497
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc1f0f7f01fcf3c010304c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc333cfbf3efccc33230f8ffd33f7cfdfff7c3e
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 751939497
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc1f0f7f01fcf3c010304c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc333cfbf3efccc33230f8ffd33f7cfdfff7c3e
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 761539497
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d0307c01fc07cc13cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf3f0ccf3efcfbf3330fbffd0ccbcfd03f4cfd3ff7c3e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 716747497
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0cf3fc0cc0332fc038f0f3fc3f400c13c3f7f03c000c3f0300ccf3c032
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 719947497
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd00304c0fdf03f7f03c000c33030fc0c0333c
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff0333c3ccc03300ccb300efc03bc033
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 726347497
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc33fccc0f3f03bf0e3ff7ffd0ccbcce
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 732747497
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffdfcf00c133f4c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfcf3f33bc33fccfc0e3c3800e00c8332303bf0e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 742347497
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc33fccc0f3f0fbf3e3ff7ffd0ccbcfe
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 745547497
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cc0cf3fc0f803323c0fbf0333c3f7f00100307f03c000c3f0300ccf3f0fd
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 751947497
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cc0cf300ccbf03efc0cc00c13c3f7f03c000c3f0300ccf3f0fd
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 761547497
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc33fccc0f3f0fbf3e3ff7ffd0ccbcfe
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 4547155497
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cff00f3c3cc0332fc0cff0f3fc3f400c13c3f7f03c000c3f0300ccf3c032
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 1987171497
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff3f3fc0cff0c3fcf0ff333fc0ccf3c03cfc0f3f030000c0f030300f003fc
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c30cf3c3cc0cf3cc33c0332cc0ccf0fd0c3f730fdfc3f7f033
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 3267171497
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3fc3ff030f0cf0f3c3f3000c3c3003c03f0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc3043c1cf07001cc04ffcf3f03fcfff00c1
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f32fff4c32f0c83fdcff4cfdccf70fdf3f4ffd
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03c0f3f0cff33f3cff0f
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 8387171497
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ffc03043fcfcf3cfc3ff033c30f3c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0fffcfc0f333fcf303cccf3f0ccffdfff4332fcccff3
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 9667171497
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43c100f4c3d3ff3ffc33f3cfc0ff00c1
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1091tll c1091tlr
noncomputable def c1091trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc332f0cff33f3f4ffd3cf7f3d33f7ffd
noncomputable def c1091trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffccc0ff03ff0f
noncomputable def c1091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1091trl c1091trr
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091trl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trl.values = true := by
  decide +kernel
theorem c1091trr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trr.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1091trl c1091trr (by decide +kernel) c1091trl_closed c1091trr_closed
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 12227171497
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f03f0ffc0c3c3cc3f3000c0c30f0c3cf0
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c103f4ffcfcf3cfc0ff3ffc
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cc0333ff7ffd0ccbc33
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 14787171497
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00c10ff3f3cf3f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cff3303cc3323ff7ffdf0cfff3
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 18627171497
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00c10ff3f3cf3f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cff3303cc3323ff7ffdf0cfff3
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21187171497
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc13ff3ffcf3f3f3c33f03fcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccff03cfc33fccfffdf3f4ffd0ccbcf3
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 22467171497
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf07ffc03043fcfcf3cfc3ff3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33fc0f3f0cff33fff7cfd0ff4ffd0ccbcf3
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 25027171497
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ffc03043fc33f3cfc3ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3f303cfcf3f0ccffdfff4332fccfff3
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 8387179497
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3fc33fccfffd0ff4ffd0cc80f3
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 9667179497
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f40c1f3f3ffc0f04f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fff303cfcf3f03fc33fff43320ff40fd33f7cfd3ff7f33
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 12227179497
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cf0ffc0f3000c0c30f0c3f30
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffc3cf3f3cf3f00c1
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccc3320ff4ffdfff4033
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0fffcc00f303cf0f
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 14787179497
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc33fccfffd0ff4ffd0cc80f3
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 16067179497
noncomputable def c1102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbd6000f294000372dca54ddf3db63900000003201000196e4804004b724b9c4dde3cb6391377800058c00000000601eb4800018000120192e71377b72d8e4
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbe339cf754004e5b96ddbbe3b6cf756ef88e73dd5bbe2d9cf755377ce7b6c5bbe201cf7553778e7b6c5026e3cb72f409bcf6dcbd4dded9edb16ef8e5b3dd5
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337748592301) c1102tll c1102tlr
noncomputable def c1102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e0800037243827c6a39ce7b5f1ab6739ed7c6b39ce7b5f1a80739ed7c6b96ce7b5f1ab72d9e57c6a000e795f1a8f2d9e57c6b3db6795f1aedb39ed
noncomputable def c1102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ef8b67bab7bbe339eeadeef8e5b9ab7bbe3b6e6adeef88e7bab7026f96e5e4c09bedb97930000321d20c0006487483026e000de4eef88079ab7
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3226996835459) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1323013853) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x139edb3d8e7bdb7396e403cce736ce639cf6d9e5b300e73db5b968f2d6e4801900018000), (unpackWindows 6 3 5 0x9bddf14ddf77ac0048000), c1102t⟩
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tll.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlr.values = true := by
  decide +kernel
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337748592301) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trl.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trr.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3226996835459) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1323013853) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 18627179497
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc33fccfffd0ff4ffd0cc80f3
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 21187179497
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1fff00c1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3ffccc332f0ccffdf3f43fdfff40f3
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 22467179497
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc33fccfffd0ff4ffd0cc80f3
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 25027179497
noncomputable def c1106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43c133f7ffc33f3cfc3ff00c1
noncomputable def c1106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1106tll c1106tlr
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3f303cfcf3f0ccffdfff4332fccfff3
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106tll_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tll.values = true := by
  decide +kernel
theorem c1106tlr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tlr.values = true := by
  decide +kernel
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1106tll c1106tlr (by decide +kernel) c1106tll_closed c1106tlr_closed
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 716787497
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1cccf0f33cfccf3f03c000c3f0300c0f0333c
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce30ccbc332c003803323c3f7f0fd000cb0332
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3fc0cc00f3c03cff3ce0cf3b33ce3cf38f033
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cfccf3033cf0cf3333cc3cf3
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 732787497
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x262cc4ef540988ef3bd502633bcef5400000032014c6b76626c131ae1989b08bd6000ee9531ade779b00013866227131a80779b00012019227000000001807ad20000601317800058c0013766227131ae2779b0
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x262cc32b8c0988eecae302633bb2b8c00033074838bd6000120c0000c874830262000de4c004e27764602623bb30f8004de776460000cc330980005d9838200018660e080004eecc264c5e01dd8b8004dd98646
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x30cc5d98c4ef79dc03bb3139de63bcd9864eec1dd801900018000), (unpackWindows 5 3 5 0x1314c5f17ac0048000), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 745587497
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cc0cf3fcff833fe3cffbf033fc3f400c13c3f7f03c000c3f0300ccf00332
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 8387195497
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40c133f7cfc3cf3f3cfff3c3cffc0c3cfcc0030f0c0330f3c033c
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffc3fff3f03fccff3cc0f333cfc33fff4332fcccff3
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 9667195497
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfff03010307c3d
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3303cc032f3f4ffdfff4332
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff03ff0f033fccf
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 16067195497
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff033cff0333c3cc33fffc3f400c13c3f7f03c000c3f0300ccf00332
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 21187195497
noncomputable def c1113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3cf000c3c30fcc03f0
noncomputable def c1113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fcfcf0cfcf3f0ffc
noncomputable def c1113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1113tll c1113tlr
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3ffcf3fccc0f30ccbcfd3ff7ffdf0cfff3
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113tll_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tll.values = true := by
  decide +kernel
theorem c1113tlr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tlr.values = true := by
  decide +kernel
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1113tll c1113tlr (by decide +kernel) c1113tll_closed c1113tlr_closed
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 22467195497
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3fffcfc3ff3ffcf3fccc0f30cc83fd3ff7ffdf0cc3f3
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 719867557
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3033cc030e00cc8000e000cc00c100334303c000c030300ccf00ccd
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 751867557
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc0cf300cf80332300fb3033cc33400c10c334f03c000c0f0300ccf00ccd
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 710339557
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c130f0f3cf0070f00fc333000c303003c33f0
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f30cc8c0e0c38c3d3cf4fc1f3043c1ff040fd
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 726339557
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e03f4c3d3cf43320307c01fc04c3c00c003c3cf3cc1
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 729539557
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf304f01fc040c10004c0100c0c3c3cf3c01
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30038c0e3c3803230f4f3d03f4332
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 732739557
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0e3c3833203f40320038c3d0307cc1f00403030f0f3cfc04f3d
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 758339557
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f0103040fc00c0c3c3cf3c01
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80fdff04c3d3cf4332
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 761539557
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8f3d03f4c3ef307f010304f3c00c0c3cf004c3d
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 764739557
noncomputable def c1123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04cfc00c0c3c3cf0ffc
noncomputable def c1123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dff04c3df0f7f3d
noncomputable def c1123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1123tll c1123tlr
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffe03cc3fe33fbcfe3ffbf3ef0f8f3e0fc8ffdfff433230f80fe
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tll_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tll.values = true := by
  decide +kernel
theorem c1123tlr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tlr.values = true := by
  decide +kernel
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1123tll c1123tlr (by decide +kernel) c1123tll_closed c1123tlr_closed
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 710347557
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0fc33f030f00f000c3030ccc30f0
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3303830e3c380fd33043c13f04332
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 719947557
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3033cc330e00ccb300e300cc00c1303f7303c000c330300ccf00cfd
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 745547557
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbf010304f3c00c0c3cf007cc1
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 751947557
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cc0cf30ccf80332fc0fbf033fc3f400c13c3f7f03c000c3f0300ccf00cfd
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 713539577
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043013c0400100c0c3c3cf0c01
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e033833200f433d00c800e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 3279843577
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f0cc80ce03cc3010304f3c00c0c3c0004032
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 745451577
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e03f8f0d3f04c0d0cc80c130f0f3cc3c0030c0c3330cfc0cc1
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 8428643577
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2fccbc320cc80f23ff3f3c33f033c00c0c3c3cf00c1
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f30fcfccf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 21228643577
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e0fcbff2fccbc320ccbcf2fff03fc3ff0f3c00c0c3c33f00c1
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc0f30fcfcff3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 2031843577
noncomputable def c1133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f0f3cf0f333cfcf33f0c0f333000c3030c3c0c3c
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbfc1f304fc10ccbffc03073fcf3f03fc3ff0cc1
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1133tll c1133tlr
noncomputable def c1133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333ccffef3f83fefffbf3e03f833e3fcbff23cf8cfe
noncomputable def c1133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fc0f3c3fff30fccff3303ff0f
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tll.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlr.values = true := by
  decide +kernel
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trl.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trr.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 4553443597
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf0cc800e0c383010304f3c00c0c3c0004032
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 4585443597
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf0cc803e0cf8f010304f3c00c0c3c3004cc1
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 17353443597
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30383323cc8f0ec3073010304f3c00c0c3cc004c32
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 17385443597
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 18627091597
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337ffcfcf3cfc030433c30f3c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff30ffcf3ffcff330ccbc3303cfc3f
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 18627099597
noncomputable def c1139tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1139tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df03430d3c3400dfff00010304c0d
noncomputable def c1139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1139tll c1139tlr
noncomputable def c1139trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3303cc032f334fcdff34332
noncomputable def c1139trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3f30ffc3f3cfc0ff
noncomputable def c1139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1139trl c1139trr
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1139t⟩
theorem c1139tll_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tll.values = true := by
  decide +kernel
theorem c1139tlr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tlr.values = true := by
  decide +kernel
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1139tll c1139tlr (by decide +kernel) c1139tll_closed c1139tlr_closed
theorem c1139trl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139trl.values = true := by
  decide +kernel
theorem c1139trr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139trr.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1139trl c1139trr (by decide +kernel) c1139trl_closed c1139trr_closed
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 18627171597
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ffcf3f03fc3ff00c1
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f30ccbc33fccfcf3
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 18627179597
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f40c1f3f3ffc0f04f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff3cfff3f33fcc3ff3cfff3fccfffd0ccbc3303cfc3f
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 774251217
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320c38c0d0f04fc13c340c10fc33f003c0030c0c3330c3c0cc1
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 777451217
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f33c34fc1303433233073f0030733000c3030c3c03c1
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 780651237
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c10cc3733c1c030433c13cf04c0ccf0333c0f0000c0c0f0c003000c1
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c0cc8c332f0cc8f3cdfcf3433cd3cc37f30dccf340332
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf33fc3bff0e033cfcf0e0fc3b0f0ef0fc80f0e33c3b3f0e
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccfcf30f3cf3cf3ff3cccff3
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 780651257
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000d0cc34f3c10cf0733c1fcf07c0cc00307c0f0000c0c0f03033300c1
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c0cc8c332f0cc8f3cdfcf3433cd3cc37f30dccf340332
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf33fc3bff0e033cfcf0e0fc3b0f0ef0fc80f0e33c3b3f0e
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccfcf30f3cf3cf3ff3cccff3
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1146M : Machine 4 := unpackMachine4 780651277
noncomputable def c1146tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c130333c0cc00307c0f0000c0c030303c0c00c
noncomputable def c1146tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330d0c037300d0cc34f3c1cc30433c1ccf07f3c1
noncomputable def c1146tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1146tlll c1146tllr
noncomputable def c1146tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300323cf37f3cd000c833cdfcc3430cdcc33733cd
noncomputable def c1146tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc800f2c0cc8c332f0ccb00f2
noncomputable def c1146tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1146tlrl c1146tlrr
noncomputable def c1146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c1146tll c1146tlr
noncomputable def c1146trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0e03c3b0f0e33c38c30ec0038030ec0c3bc30e
noncomputable def c1146trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc0f3f03cc00f3cfc38ff0effc3b00f3
noncomputable def c1146trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1146trll c1146trlr
noncomputable def c1146trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3ff3cc03f3c0fcf3cf3333cfccf30f3ccfcf3
noncomputable def c1146trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1146trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1146trrl c1146trrr
noncomputable def c1146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1146trl c1146trr
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1146t⟩
theorem c1146tlll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlll.values = true := by
  decide +kernel
theorem c1146tllr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tllr.values = true := by
  decide +kernel
theorem c1146tll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1146tlll c1146tllr (by decide +kernel) c1146tlll_closed c1146tllr_closed
theorem c1146tlrl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlrl.values = true := by
  decide +kernel
theorem c1146tlrr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlrr.values = true := by
  decide +kernel
theorem c1146tlr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1146tlrl c1146tlrr (by decide +kernel) c1146tlrl_closed c1146tlrr_closed
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c1146tll c1146tlr (by decide +kernel) c1146tll_closed c1146tlr_closed
theorem c1146trll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trll.values = true := by
  decide +kernel
theorem c1146trlr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trlr.values = true := by
  decide +kernel
theorem c1146trl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1146trll c1146trlr (by decide +kernel) c1146trll_closed c1146trlr_closed
theorem c1146trrl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trrl.values = true := by
  decide +kernel
theorem c1146trrr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trrr.values = true := by
  decide +kernel
theorem c1146trr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1146trrl c1146trrr (by decide +kernel) c1146trrl_closed c1146trrr_closed
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1146trl c1146trr (by decide +kernel) c1146trl_closed c1146trr_closed
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 780651337
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3030c003300ccc30f30c3c0c3000c3030ccc33f0
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3f20cc80f20c380cd3334c0d3304fc13c34fcd
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 780651357
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc13304c01c3333cc3c073f0c03333000c3030c3c330c
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30fc800e0c380320cc8ccd3034f0d3f340f2
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 780651397
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c01fc0730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3f34f0dfc34ccdff04c0d3307cc13f07c0d
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e3c3b3f2303bc0e03cb0f2c0c8332ccc83f2
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fccc0f330cfc333ccccf3
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 780651437
noncomputable def c1150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0700c10cf07c0fccc0f0c0fc00307003cf03c0003c3c0c000300c0c33030303c0c03c
noncomputable def c1150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cdccf34f3cdcc337c0cd0c33433cdc0337f30d00337330dfcf04330d3cc34c0cd
noncomputable def c1150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1150tll c1150tlr
noncomputable def c1150trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0ecfc38ff0ef3c3b0f0e33c383f0ef0fcb03f230fcbc332c0cc8c33200fc80f0e
noncomputable def c1150trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3ff3cf3cf33f3cfccf3c33ccccf30f3cc0ff3
noncomputable def c1150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1150trl c1150trr
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1150t⟩
theorem c1150tll_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tll.values = true := by
  decide +kernel
theorem c1150tlr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tlr.values = true := by
  decide +kernel
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1150tll c1150tlr (by decide +kernel) c1150tll_closed c1150tlr_closed
theorem c1150trl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150trl.values = true := by
  decide +kernel
theorem c1150trr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150trr.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1150trl c1150trr (by decide +kernel) c1150trl_closed c1150trr_closed
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 780651457
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc307300100304c03c000c0c030303c0c0fc
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3730cd0cf34330d0cf0733c1cc03430cd
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1151tll c1151tlr
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccc3f303fcc0cf333c38c0f300fccc30e30038030e00fc80332003cb00f2c0fc80f0e
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 780651537
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff33fc03f303cccf30fccfc0cf00fc333000c3030c3c0ff0
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30fc833203c830e0f34f0d3334fc133043c13034fcd
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 780651557
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1330733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20c380f33f343323034f0d33340f2
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 780651597
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc0f333cc3f30f000c3030ccc33f0
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c37fc13307cc13f04c0d
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1154tll c1154tlr
noncomputable def c1154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fc8332f334fcdff340f2
noncomputable def c1154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf33c3bf0e03cfcf3
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trl.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trr.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 783851257
noncomputable def c1155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc304f0c10030700c10c307c0f030033c030000c0c030303c30001
noncomputable def c1155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c803323cc3430cdcc334f00d0cc34300dccf04f3c1cc037330d
noncomputable def c1155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1155tll c1155tlr
noncomputable def c1155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc3800f3c3c38cf0e0fc38330eccc3b030e30cc8030e30c380f0e
noncomputable def c1155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fcc3cf3cf3cc03f3033cf0cf3303cc30f3cc3ccccf3
noncomputable def c1155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1155trl c1155trr
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1155t⟩
theorem c1155tll_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tll.values = true := by
  decide +kernel
theorem c1155tlr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tlr.values = true := by
  decide +kernel
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1155tll c1155tlr (by decide +kernel) c1155tll_closed c1155tlr_closed
theorem c1155trl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trl.values = true := by
  decide +kernel
theorem c1155trr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trr.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1155trl c1155trr (by decide +kernel) c1155trl_closed c1155trr_closed
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 783851277
noncomputable def c1156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0700c10c30730c1f03c0c00c000c0c030303c000c1
noncomputable def c1156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc830cdcc33700320cc37330d3cf04300dcc034f30d
noncomputable def c1156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1156tll c1156tlr
noncomputable def c1156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccf0e0fc3b3f0e30c380f0e30cc8030ec0c3b0f0e
noncomputable def c1156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3cf3cc03f3c0fccccf3303cc0cf3c33cc3cf3
noncomputable def c1156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1156trl c1156trr
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1156t⟩
theorem c1156tll_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tll.values = true := by
  decide +kernel
theorem c1156tlr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tlr.values = true := by
  decide +kernel
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1156tll c1156tlr (by decide +kernel) c1156tll_closed c1156tlr_closed
theorem c1156trl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trl.values = true := by
  decide +kernel
theorem c1156trr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trr.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1156trl c1156trr (by decide +kernel) c1156trl_closed c1156trr_closed
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 783851297
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c1c0304c00c000c0c0f0f03c03001
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccb30cd00cc8f30d3cf04330dccc3430cd
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f0ecfc3b0f0e0003b000e03c38cf0e
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc3cf3033cf0cf3333cf3cf3
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 783851337
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc330cc003300c0c30f30c3c0c3000c3030ccc33f0
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33f343320c38f0d0334fc10304cc13034ccd
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 783851357
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1c3333cc30073f0c03333000c3030c3c330c
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30c380330cccfcd0cc8f0d3f04c0d333400e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 783851397
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf04f0010030700c1300303001000c0c0f0f03c33001
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x380332c0cc8c3323cc3430cd3cf04330dccc3730cd
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc3f0ecfc38003303c3b0f0e30038300ecc038cf0e
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcf3cf300fcf03f3c33ccccf30c0cf3033033cc3cf3
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 783851437
noncomputable def c1161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f3003c300f0c0f0000c03030cc0c3c0f0
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0334f30d00334330d0cf0733c13cf07330d
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1161tll c1161tlr
noncomputable def c1161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e03c3b0f0e33c3b03320c33730cd00cc8c332
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc3cf3033cf0cf3333cf3cf3
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1161t⟩
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tll.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trl.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 783851457
noncomputable def c1162tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c1cc00400c1c0304c03c000c0c0f0f03c03001
noncomputable def c1162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccb30cd00cc8f30d3cf04330dccc3430cd
noncomputable def c1162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1162tll c1162tlr
noncomputable def c1162trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333c383f0ecfc380f0e0003b000e3003b0f0e
noncomputable def c1162trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc3cf3033cf0cf3333cf3cf3
noncomputable def c1162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1162trl c1162trr
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1162t⟩
theorem c1162tll_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tll.values = true := by
  decide +kernel
theorem c1162tlr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tlr.values = true := by
  decide +kernel
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1162tll c1162tlr (by decide +kernel) c1162tll_closed c1162tlr_closed
theorem c1162trl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162trl.values = true := by
  decide +kernel
theorem c1162trr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162trr.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1162trl c1162trr (by decide +kernel) c1162trl_closed c1162trr_closed
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 783851497
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf04f0010030700c1300f03001000c0c0f0f03c33001
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x380332c0cc8c3323cc3430cd3cf04330dccc3730cd
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc3f0ecfc38003303c3b0f0e30038300ecc038cf0e
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3cf3cc03f3c0fccccf3cc0cc0cf3c33cc3cf3
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 783851537
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fc0ff333c3fc303c03f0cf00fc333000c3030c3c33f0
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3320f34fcd0c38c0d3c343c10304cc13f04ccd
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 783851557
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cc830e03ccccd3f04c0d3c34fcd
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 783851597
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30433c1c030430c1cc307c0f0300f3c030000c0c030303c000c1
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332c0cc8f30d0c33730cd3c034330d3cf04300dcc037330d
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0e003cf0f0e33c383f0e0cc3b330e00c3b030e30c380f0e
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fcc3cf3cf3cc03f3033cf0cf3303cc30f3cc3ccccf3
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 790251217
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03ccf0d3f04c0d0ccb3f0030733000c3030c3c0cc1
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 793451217
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc830e3c34fc1303403203073f0000733000c3030c3c0cc1
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 796651217
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8c0d3c3433233073f0030733000c3030c3c0fc1
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 799851217
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c070f000c3030ccc33f0
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc3323f04c0d3c3400e
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 806251237
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3030c0fc33f03fc00f0c3c033000c3030ccc0cf0
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03ccf0d0f343320f04fc10f300c13304c0d
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 806251257
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x103303cc00333f03fc030c33c00f0c3c033000c3030ccc03f0
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80f300c80cd0f343320c3400d30343c10304cc13f04f0d
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 806251277
noncomputable def c1173tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0f03c030f0cc3c03030000c0c030f00c0c0f0
noncomputable def c1173tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3300cc30330300cccfc0f3f00003000cc
noncomputable def c1173tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1173tlll c1173tllr
noncomputable def c1173tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf04f0c10cf0430c130f3000c1c030730c1
noncomputable def c1173tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400cdc0337330d0c034f00d0cc34f30d
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1173tlrl c1173tlrr
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c1173tll c1173tlr
noncomputable def c1173trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3233f343fcdcff340fcd30f3433cdccf370fcd
noncomputable def c1173trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf8033ec0cf8003e00ccb033230ccb003e
noncomputable def c1173trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1173trll c1173trlr
noncomputable def c1173trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fb3f3e003f8cf3ecccf80f3ec3cf83f3e
noncomputable def c1173trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3ccccf30f3cc0cf3c03cc30f3cc3cf0cf3
noncomputable def c1173trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1173trrl c1173trrr
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1173t⟩
theorem c1173tlll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlll.values = true := by
  decide +kernel
theorem c1173tllr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tllr.values = true := by
  decide +kernel
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1173tlll c1173tllr (by decide +kernel) c1173tlll_closed c1173tllr_closed
theorem c1173tlrl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlrl.values = true := by
  decide +kernel
theorem c1173tlrr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlrr.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1173tlrl c1173tlrr (by decide +kernel) c1173tlrl_closed c1173tlrr_closed
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trll.values = true := by
  decide +kernel
theorem c1173trlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trlr.values = true := by
  decide +kernel
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1173trll c1173trlr (by decide +kernel) c1173trll_closed c1173trlr_closed
theorem c1173trrl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trrl.values = true := by
  decide +kernel
theorem c1173trrr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trrr.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1173trrl c1173trrr (by decide +kernel) c1173trrl_closed c1173trrr_closed
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 806251337
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33c33f03fc333000c30300cc30f0
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f343320cf8c0d0304cc13f04f0d
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 806251357
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04ff003303ccc3c0cf000c3030ccc33f0
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83320cf8f0d3304fc130343cd
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 806251377
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff003330f000c3030ccc0cf0
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf8f0d3304fc130343cd
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 806251397
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff003330f000c3030ccc0cf0
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc833e0cccf0d3304fc130343cd
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 806251437
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3f0f03c0c3f3003cfcfc0003cf00f333f0f03c033f0fc0c000300c0c33030303c0f3f0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdfcc3400cdccc37f3c10cc34f30dccf0700c10cf07c3fcc0ff0c3fc00304f3c1
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c332c0cc8c332fff373fcd3ff340332f3f370fcd33f37f0cdf0334f0cd03f343fcd
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3ffcfb3f3e3fcfbcf3ec3cf8cf3e0fcf80cf3
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 806251457
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f003fc3cfc0003cc00f3c0f00cfc33030000c03030303c333f0
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3400cd3cf04330dccc3700c10cf07300130ff030010030733c1
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc8003ecff340332c0ccb0fcd33f3730cd3033430cd03f343fcd
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cc0cf3c33ccccf333cf83f3e300f80f3ec3cfb3f3e
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 806251537
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f03fc00fcc3c0cf000c3030ccc03f0
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f343320cf8c0d33043c13f04f0d
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 806251557
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc0ff003f30f000c3030ccc0cf0
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f343320cf8c0d33043c13f04f0d
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 806251597
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c33f03fc30f000c3030ccc0cf0
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10304cc1f3043fcccf00fcc3f33fc
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c1182tll c1182tlr
noncomputable def c1182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f37f0d3037c0d3c34ccd
noncomputable def c1182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30cf8f3efcf8cf3
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182trl.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182trr.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 809451217
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccf0d3f04c0d0ccb3f0030733000c3030c3c0cc1
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 4652651217
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034fc13307cc1ff073f0030733000c3030c3c30c1
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc803e33cbcf23fcb3323ccbc32fc34c320ccbf32
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe3ffbcfec3f8cfe0ff8f3efcf833e30fbc3eccf80fe
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33ccf303cf0f3f3ccccf
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 5932651217
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8330d0c0c800c1000c0c0f00c00433c1
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c0cf3000f80f3e000cc000f
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 8492651217
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33073f0030733000c30300cc30f0
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e03cccf23034f0d0cc8ff2
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 9772651217
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10c040c133070f000c3030ccc33f0
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e03cccf23c340320cc8ff2
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 11052651217
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c33e03cccf23c343323fc8fc10304cc1c3c0030c0c3330cfc0c0d
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 12332651217
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f040c133070f000c3030ccc33f0
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33303ccff23c3433233c833e
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 17452651217
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8332fcc8f0dff04c0df0cbcc10304cc1c3c0030c0c3330cfc0fc1
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff80f3f3ffcfefcf8cfe0cf8ff2ffcbc3e3cf8ffe
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 18732651217
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f20cc37f03200cc800c1000c0c0f0fc00433c1
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3c3fff0ff0cffc0cf3fc0f80f3efc0cff03f
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 21292651217
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cfc00c133070f000c3030ccc03f0
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e03cccf23034f0d0cc8ff2
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 22572651217
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c133070f000c3030ccc33f0
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e03cccf23034f0d0cc8ff2
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 815851257
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d0cc34f0c1fc30433c1f00330001000c3c030303c000c1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf0f3fc3cc0cf33ccfbf33ef00c803320ccf80f3e
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3f00), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 815851277
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c304c0f0000c0c030f00c3c00c
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c337f00d0cc37300dfc30433c1ccf04f00d
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8f33efccf8333e00cc8033ef0cfb333e
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcc0cf30cfccf0f3f03cc30f3cc3cff0f3
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 815851297
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c1ccf07f0010030700c1f00303001000c0c0f0f03c0f001
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ec00f80332c0ccbc332fcc34f0cdfcf04330dccc37f0cd
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3ec00cc3f3ecfcf8ff3e03cfb0f3ecc0f8f03efc0fbcf3e
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcffcf30cfcf33f3c33cfccf33c0cff033033ccfcf3
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 815851337
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f30c3c3c3000c303030c3330
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c133070ccc03030ccc333cc
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0334ccdf334f0dff04c0df037f0d
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f30cf8f3efcf8cf3
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 815851357
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d3f07fc13034cc13c07f010307cc1
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf8332fc37ccdff3403e
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff3330cfc333ccc0f3
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 815851397
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3330f000c3030ccc33f0
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037fc13037cc1fc040c13304fc1
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf8332fc37ccdff34c3e
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3f0ccf33fccccf3
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 815851437
noncomputable def c1200tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0307003cf00f000c1303c3c0f0000c03030cc0c0003c
noncomputable def c1200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cdfcc3400cdc0334330dccf04f3c1fcf07330d
noncomputable def c1200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1200tll c1200tlr
noncomputable def c1200trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfbcf3e0fcfb3f3ef0cc80f3efc3340332c0ccb0f3e
noncomputable def c1200trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccfcf3033cf0cf3f33cffcf3
noncomputable def c1200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c1200trl c1200trr
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1200t⟩
theorem c1200tll_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tll.values = true := by
  decide +kernel
theorem c1200tlr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tlr.values = true := by
  decide +kernel
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1200tll c1200tlr (by decide +kernel) c1200tll_closed c1200tlr_closed
theorem c1200trl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200trl.values = true := by
  decide +kernel
theorem c1200trr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200trr.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c1200trl c1200trr (by decide +kernel) c1200trl_closed c1200trr_closed
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 815851457
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33403320cf0733c10cc34f001fc007c03c000c0c0f0cc00400c1
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcf33f33c0cff033033cc0f3ef3cf8f03e0c0fb303efc0fb3033
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 815851497
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd00cc833c1ccf04330d3c007f001000c0c0f0f00f000c1
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfccf033fc0cc0cf303cfbcf3ecc0f8f03efc0fb3033
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 815851537
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3030ccc0cf0
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1cff00c133070fcc0f333c03f03fc
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc37ccd0f37c0d3f07fc13034f0d
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff3e0cc833e3cf80f3
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 815851557
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f07fc133073fc0307cc1ccf33f0c0f333000c3030c3c30fc
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff3e03cfcf30cfbfcd0ccbf0df034f0df334f3e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 815851597
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f07fc133073fc0307cc1ccf33f0c0f333000c3030c3c30fc
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff3e03cfcf30cfbfcd0ccbf0df034f0df334f3e
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 822251217
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc833e30343c13f04f0d03070f0cfc333000c303003c0cc1
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 825451217
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccf0d3f04c0d0ccb3f0030733000c3030c3c0cc1
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 828651257
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x133a35ad6c0a5b0d6b5b0296c006d6c04ce836b5b0296c0dad6c04ce836b5ae133a35ad6b80000000060009a00036904ce801b5ae133a006d6c0
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x99b5b0a2d4d2c01b5d040998daea2d0266d6ba8b40998db0a2d00120192874004b61ba1d0268d6c2db009a361bb6c0000000c804004c37ba1d
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41353415532) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x361b38200010dece0934b0db0c6d4d2cd6c31b400000643820266d6b614534b0dad8614d2cd6b5d04004806d851026636b614534b35ad861
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12d82e74c00043674830001bd9d20c004b5cb9d30268d6b976809a35b05da0000d86f698004b5b0dce026836b97680000c87483
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14355878) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325817059137) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x86f6d86dad80db06b5c36b9ad68dad00da01900018000), (unpackWindows 5 3 5 0x2696026804cc0048000), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41353415532) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14355878) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325817059137) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 828651297
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc80409c0e34d74629200008071a980002014df000135d277c0004d7400000000603536000050c0270000e242f7c0004d74
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11a74e0b1a98003645001201c698400000643824dee02770f677b809dc3d00131a7707409b809dc3dd4ee02770f6f7b809dc3d
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208372253) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x321d20e77c009d7eabdf00275faa6c50000483be340013b3809c009d7ea000038d3a9b536009d7aa4e340013b3937c009d7ea
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b93afbe3d4ee4ebef8d37b93afbe39dee4ebef8c00493afbe3be34000264f1a993afbb34e3401c674c09b93afbe3
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87716995) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664221920934) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8d3a027471a007100c800100018000), (unpackWindows 16 3 5 0xbe349c6af7c4ef84df004e2f7bcef74defa9dc09be353d4d936280048000), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208372253) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87716995) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664221920934) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 828651337
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3030c003300ccc30f30c3c0c3000c3030ccc33f0
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30cc80f20cf80cd3334c0d3304fc13c34fcd
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 828651357
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1c3333cc30073f0c03333000c3030c3c330c
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0f200f833e3334fcd3f04c0d3c34332
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 828651397
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc13307cc1fc073ccf0040c1cc333f0c03333000c3030c3c30cc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccc0f303f833e3cf8c330fc833203c8ccd3034f0d3f34c3e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 828651437
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x132a806f7c0026437c2b724c580035bc6318000163009900037904c9801bd6f18b5800058c5ad800016316c58000180000000006016b58000180631600006016c6000058c
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc8748300010b9d20c0003e17382026437bd9540000064382000037c2e996c6000362d6318000d8b58b5800362d00120192474004be1791d5ad8000d8b4004806f849
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1f0b8df000de01900018000), (unpackWindows 9 3 5 0x1324c98c6316c62d6c9316c5ac0048000), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 828651537
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff33fc03f303cccf30fccfc0cf00fc333000c3030c3c0ff0
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0f23f343320cf8f0d3334fc133043c130343cd
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1215M : Machine 4 := unpackMachine4 828651557
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f20cf80f33334fcd3f04c0d3c34332
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 828651597
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3334c0df304fc1ff07c0d
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f83f2ff3433203c833e
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30ff8ffefff8cf3
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 831851217
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccf0d3f04c0d0ccb3f0030733000c3030c3c0cc1
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 2051059237
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c33001cc043f000c033003c000c
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f3203ccf0d0f073c13034c32
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 2051059277
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c0430c00c000cc03330c
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0dc30700d303730d
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ccbf3203c8332c0c8c32f0cb332
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f3f333cfcf30fcc0cf
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 2051059337
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc8f0d30c8f32c307301030430c00c000cc004c0d
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 2051059357
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc323c340320ccb0c1cc040c10004030003030cc004c0d
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 2051059537
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307301030433c00c00f000f3001
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc32cf04c0d3c34332
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 2051059557
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc8f0d30c8f32c307301030433c00c003cc004c0d
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 4614259217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cc040c1c3043f000c033003c3001
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf003830e03cc3323034f0d30c8f32
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 4630259217
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00383323cc830e3c370c1303730100c30010304c32
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 4646259217
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0dcc040c1c304001c004f3000c0c3033c0301
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cf3200f833e00c8c323c340cd0f34332
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 4662259217
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0730100c00f0c0040c1
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e03ccf323c34c320cc803e
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 5910259217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c370c13304c0dcc04f0100c300130040c1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3003c30f0c380330cc8f320038333
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 5942259217
noncomputable def c1229tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc001f000400010f3c33cf0c00040cf0c33c300f0000c000f0303c0ccf0
noncomputable def c1229tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c10cf0703c1f330403c130f040cc1c3304c0c10030700c1f0304ccc1
noncomputable def c1229tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1229tlll c1229tllr
noncomputable def c1229tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0d0fc34f30d0cc37330d03c34f00d00c34300d00034c00dcc034c30d
noncomputable def c1229tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcb003200f3703cd30f340ccdc333700cd3fc3400cd0c3343ccd
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c1229tlrl c1229tlrr
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1229tll c1229tlr
noncomputable def c1229trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc80f32cccc8f332c3ccb033230cc8f0320c0cb303200cc83332
noncomputable def c1229trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cc30f3c00cc00f3c03cf0f3e33cfb003e3fcc8003e03cf80033
noncomputable def c1229trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1229trll c1229trlr
noncomputable def c1229trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030f30c3cc00f0003f000f00c3f3cf300fccccf3033cf0cf30f3cf03f3
noncomputable def c1229trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccf0333f0ccf3333cc0cf0c33c00cfc3c3ccf0fc033f30cf
noncomputable def c1229trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3855) c1229trrl c1229trrr
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1229t⟩
theorem c1229tlll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlll.values = true := by
  decide +kernel
theorem c1229tllr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tllr.values = true := by
  decide +kernel
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1229tlll c1229tllr (by decide +kernel) c1229tlll_closed c1229tllr_closed
theorem c1229tlrl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlrl.values = true := by
  decide +kernel
theorem c1229tlrr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlrr.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c1229tlrl c1229tlrr (by decide +kernel) c1229tlrl_closed c1229tlrr_closed
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trll.values = true := by
  decide +kernel
theorem c1229trlr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trlr.values = true := by
  decide +kernel
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1229trll c1229trlr (by decide +kernel) c1229trll_closed c1229trlr_closed
theorem c1229trrl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trrl.values = true := by
  decide +kernel
theorem c1229trrr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trrr.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3855) c1229trrl c1229trrr (by decide +kernel) c1229trrl_closed c1229trrr_closed
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 8451059217
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c3323c34c323cc80c1c30700100c0330cc04c0d
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 9731059217
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc803230c8f3230340c1c30430100c3001cc04f0d
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 11011059217
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf30c83323ccb0c1303730100c30010304f0d
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 12310259217
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f33cc8c320cc830e30370c1330730100c30010304f0d
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 12342259217
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f0730100c00f0c0040c1
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf833303cc3323034f0d30c8f32
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 14851059277
noncomputable def c1235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c04f0c00c0c0cf033f0c
noncomputable def c1235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334f0dfc37c0dc30700d303730d
noncomputable def c1235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1235tll c1235tlr
noncomputable def c1235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ccbf32c3c8332c0c8c32f0cb332
noncomputable def c1235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffff333cfcf33fcc0ff
noncomputable def c1235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1235trl c1235trr
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tll_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tll.values = true := by
  decide +kernel
theorem c1235tlr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tlr.values = true := by
  decide +kernel
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1235tll c1235tlr (by decide +kernel) c1235tll_closed c1235tlr_closed
theorem c1235trl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235trl.values = true := by
  decide +kernel
theorem c1235trr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235trr.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1235trl c1235trr (by decide +kernel) c1235trl_closed c1235trr_closed
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 14851059337
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cc80f330c8c0d3c343320307001cc04c0c00c000c3c330c1
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 14851059537
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c0073010304f3c00c03f030f00fc
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc32cf04c0d3c34332
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 17414259217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c00730103070f00fc333000c303003c33f0
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff303830e3c38c320cc8c0dcf04fc13c34f32
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 17446259217
noncomputable def c1239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304301cc040c1f3c000100c3c30fcc3001
noncomputable def c1239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0dc334ccd0c3730dc034c0df034f0d
noncomputable def c1239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1239tll c1239tlr
noncomputable def c1239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3323ccbf3230cbc32ff34032c0c8332
noncomputable def c1239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3cccf33cfbf3e03cfcf3
noncomputable def c1239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1239trl c1239trr
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239tll_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tll.values = true := by
  decide +kernel
theorem c1239tlr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tlr.values = true := by
  decide +kernel
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1239tll c1239tlr (by decide +kernel) c1239tll_closed c1239tlr_closed
theorem c1239trl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239trl.values = true := by
  decide +kernel
theorem c1239trr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239trr.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1239trl c1239trr (by decide +kernel) c1239trl_closed c1239trr_closed
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 21251059217
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cc80f330c8c0d3c343320f040c1c30700100c03f0cc073c1
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 22531059217
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff0cc8f0d30c8f32cf070c10f0730100c30010304c0d
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 23811059217
noncomputable def c1242tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1307806a835001336ce0760f800035298520000d4a4004806481d0000000060000000032010260000d444004a9b381d
noncomputable def c1242tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c28a6ce0d5f07a9b3835a41ea6ce0d690a006a835a41e01aa0d530a006a8357c2801aa0d5307a9b3835
noncomputable def c1242tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132317481013) c1242tlll c1242tllr
noncomputable def c1242tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2603536935f0a4db3835a42936ce0d6907cdb3835a428a6ce0d5307cdb38357c1f36ce0d530a4db3835
noncomputable def c1242tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1201a9b0800029b3382000136cce0a148366da4d85203536934098366da4d83e0d9b69340000064382
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265609198157) c1242tlrl c1242tlrr
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133031860277) c1242tll c1242tlr
noncomputable def c1242trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1ea6cdb08004a9b36c24c1ea6cdb09f0a006a6c27c1e01a9b0a907806a6c24c2801a9b0a90a006a6c2
noncomputable def c1242trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c2936cdb09f07cdb36c2a41f36cdb08004cdb36c24c28a6cdb09f0a29b36c2a428a6cdb09307cdb36c2
noncomputable def c1242trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819555538626) c1242trll c1242trlr
noncomputable def c1242trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x852035366fc0980d4d9bf83e035366fc0000d4d9a7a42936cdb080000c874830000d99d20c000366d9a7
noncomputable def c1242trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8520d9b5f4c098366d7d383e0d9b5f4e0f80d4d7d383e0d9b66fe148366d9bf02603535f4e1480d4d7d3
noncomputable def c1242trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40859261375) c1242trrl c1242trrr
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133069608642) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307683759810) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b66a6cdb368d4d00d401900018000), (unpackWindows 11 3 5 0x14851f0a2614852107c0098520f7c1e983c0048000), c1242t⟩
theorem c1242tlll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlll.values = true := by
  decide +kernel
theorem c1242tllr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tllr.values = true := by
  decide +kernel
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132317481013) c1242tlll c1242tllr (by decide +kernel) c1242tlll_closed c1242tllr_closed
theorem c1242tlrl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlrl.values = true := by
  decide +kernel
theorem c1242tlrr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlrr.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265609198157) c1242tlrl c1242tlrr (by decide +kernel) c1242tlrl_closed c1242tlrr_closed
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133031860277) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trll.values = true := by
  decide +kernel
theorem c1242trlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trlr.values = true := by
  decide +kernel
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819555538626) c1242trll c1242trlr (by decide +kernel) c1242trll_closed c1242trlr_closed
theorem c1242trrl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trrl.values = true := by
  decide +kernel
theorem c1242trrr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trrr.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40859261375) c1242trrl c1242trrr (by decide +kernel) c1242trrl_closed c1242trrr_closed
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133069608642) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307683759810) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 3334267217
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc37f30d0cc34c30df0c37330d00c34c0c1f030400c1000c30030c0307030d
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03c8f3320cccb3332fcccb033230ccbf0cdcc334f0cd00ccbc332
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c0fccfcf30f3cf3cf3ff3cf0cf3333cfc00ef03c8c00e033cfccf3
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33ff3f30333f33f3f0fcc33f33cfcf0ccf
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 5894267217
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc34f0cdccc37f00d0cc34f30d0c034c0c1f030400c1000c30030c0304f00d
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf003800f3303c8f332fcccbc0f20ccc8c332f0cc80332300cbc032c0ccb3332
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f33f3cc3cf3cf3cffcf3333cc0cf3c33ccf0f30c3cf30f3fc3cfccf3
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33fc30f0333f030ffcfcc030f30c3f0ccf
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 9734267217
noncomputable def c1245tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48064a1d9d2cd6b5b800000003201000188f080674b006d6e00000000060274500001809d2c000db8274b0dad6e0
noncomputable def c1245tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e801b7164099e23ca3d001388f353673a0003c29000188f349413a0003c294ce8000f0a40998003a3d
noncomputable def c1245tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1282951709) c1245tlll c1245tllr
noncomputable def c1245tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x998f11a7d4ce8d6b716673a35adc5900263c469f673a0dadc599ce801b716413a0dadc594ce836b716413a35adc59
noncomputable def c1245tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26988f1e4933a000050e0268000de4800000643820026dc469f4099b711a7d4ce6dc469f40004784382
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321120897661) c1245tlrl c1245tlrr
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321239764057) c1245tll c1245tlr
noncomputable def c1245trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x980788d204e8d6e2d1933a35b8b469ce8d6e2d1933a0db8b464ce801e2d1a73a0078b4604e836e2d1a73a0db8b46
noncomputable def c1245trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ce83c47fc8099b5b88d24ce6d6e23493398db88d24ce601e23480098db88d2026636e2348009b5b88d2
noncomputable def c1245trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41205336274) c1245trll c1245trlr
noncomputable def c1245trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x123c4793c000708748300003c4793c09d3711ff202743c47fc933a3711ff20034dc47fc80000c87483
noncomputable def c1245trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1388fe7ac099e23f9d3000188fe7ac004806f9d30000dc4793c004b711e4f0266dc4793c004c78f9d3
noncomputable def c1245trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41220644431) c1245trrl c1245trrr
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3505463282) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84289227590) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x623c6b7036e003c37111e22d6b46d6806d8f0801900018000), (unpackWindows 8 3 5 0x9ce899d013a26730266004c0048000), c1245t⟩
theorem c1245tlll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlll.values = true := by
  decide +kernel
theorem c1245tllr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tllr.values = true := by
  decide +kernel
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1282951709) c1245tlll c1245tllr (by decide +kernel) c1245tlll_closed c1245tllr_closed
theorem c1245tlrl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlrl.values = true := by
  decide +kernel
theorem c1245tlrr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlrr.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321120897661) c1245tlrl c1245tlrr (by decide +kernel) c1245tlrl_closed c1245tlrr_closed
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321239764057) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trll.values = true := by
  decide +kernel
theorem c1245trlr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trlr.values = true := by
  decide +kernel
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41205336274) c1245trll c1245trlr (by decide +kernel) c1245trll_closed c1245trlr_closed
theorem c1245trrl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trrl.values = true := by
  decide +kernel
theorem c1245trrr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trrr.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41220644431) c1245trrl c1245trrr (by decide +kernel) c1245trrl_closed c1245trrr_closed
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3505463282) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84289227590) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 12294267217
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6438200011d36d84004da3af690266000e8f533a0003b294ce968f6ca4099c74da3d0012019287400c5a3a6f80000000c8067450ed1ee80000000060274500001809d15db47ba0004e9b6a1d
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e9af9d30013db4753c004806f9d3000168eb49c00036c748300011d6920c0048ed1d4f02691d35f6809980768d202671eda348000475ec264ce8000143809a00037924ce968e94d80000c87483
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110846850) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x168f6d1d47b6d36c01dbb688ed18e9a01900018000), (unpackWindows 4 3 5 0x4ce804cc0048000), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110846850) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 16134267217
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3323cccbf30d3c337f0cdf0304330d000c3003000304f30d
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fff3f30f3fcfcff033cc33f3303cbc0f2f0038f3f3
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 18694267217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332fccc8f0cdf00c80332f0307f00d000c3003000304330d
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fff33f0f3fcfcff033cc33f3f0038f0f3fc3ccf33f
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 777467217
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc33f33c3ccc0f2f003bf0f3f00c8330d3c33400c1000c30001fc0340332
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 783867217
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cbc0f2c0ccbf0cd00ccbc332fcc34330dccc3400c1000c03001c0304f0cd
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcc33f33f3cffcf3ccfcc0cf3c33cc0033c003bc00ec00cfccf3
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 790267217
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337032fc340cd3334c0df037c3000c0c300304f0d
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf3c03830ecccb0f2003b30e
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 793467217
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cbf0df034f0df3340c10034c0100c0001f004c0d
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3ccc0ef03800ecccb0f2c03b30e
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 2079867217
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f004f01fc0733000c30300cc0c01
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332f3370320cc8f0df304c0df037f0d
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc38f0efc3bc0e003b00e303830e
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcc00f303fcf3f0cc0f333ccff3
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 806267217
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332fc3340332f033400cdc0334f0cdccc3700c10cc373030000c0303000307f30d
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccfcf3ff3cf33f3c33cfc03e033cc003e303cbc0f2c00fbccf3
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 8492667217
noncomputable def c1255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19a3ec94098800393500019a3c804004806491d0013479247400067347d800139cd1f60098e7347c80000000060009880f47c800127cd1f600000003201
noncomputable def c1255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c7cd16f809b1f345be02659a3da4809b00f45be4c647cd16f800051e43824c64000163a325800038200127a3ed14004e68fb4500000190e080990003692
noncomputable def c1255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41043949877) c1255tll c1255tlr
noncomputable def c1255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5979ce7349365e739cd205967ce73493659f39cd28c979ce734816580f9cd24d9603e73493658007cd2002d9cd16f809b67345be8c9603e734a3259f39cd2
noncomputable def c1255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4806d8cb001347b632d3196739a2f002d9ce68bc09b6739a2f4c647ce68bc00b1f39a2f0000f21d20d3190007a2f026c03e68bc09b1f39a2f
noncomputable def c1255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13137027) c1255trl c1255trr
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312489162174) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce727ce407ce7343e6803d33478007a3c801900018000), (unpackWindows 6 3 5 0x9b00164c6404c40048000), c1255t⟩
theorem c1255tll_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tll.values = true := by
  decide +kernel
theorem c1255tlr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tlr.values = true := by
  decide +kernel
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41043949877) c1255tll c1255tlr (by decide +kernel) c1255tll_closed c1255tlr_closed
theorem c1255trl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trl.values = true := by
  decide +kernel
theorem c1255trr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trr.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13137027) c1255trl c1255trr (by decide +kernel) c1255trl_closed c1255trr_closed
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312489162174) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 815867217
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03e3c3340332303c800c1000c0f001fc004330d
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3fc0cc0cf30cfcf3033cc0f8f03efc0f8f033
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 822267217
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff343cd3f37f0df034f0df3343c1ffc00c10fc003033c3cf03fc0c0d
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303cc3fecff8cf303fb03eccfb0f20ccb332cfcb0fe
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 825467217
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc8ccdfc340cdf334c0df034cc100c00c1f304f0d
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cf33e3cfb03ec3c803e0cfbf3e
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 4614275217
noncomputable def c1259tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x95910000002835644a240000004012a3589000000100400000000000c40144a79800000f3da0959e6000003cf680000000000000c01644a70000000f102a359c0000003c41559e6000003cf68
noncomputable def c1259tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25644a00000f69c4955678000f3da6145559e0003cf6985555678000f3da6155559100000f28f5644a78000f3da610000090000c4587495564400003ca3d45559100000f28f4025678000f3da61
noncomputable def c1259tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1604592909837932061) c1259tlll c1259tllr
noncomputable def c1259tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x59128c0000001c0895555403cf6968545555500f3da5a1555555403cf6968555645500f3da5a1402555403cf6968544a8d600000f69c400095403cf6968525645500f3da5a1564555403cf69685
noncomputable def c1259tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25559e0003da6139555644000f6932a59129e0003da6138025678000f6984e0095910003da4ca8955644000f6932a25644a0000047099559128000011c2644a8d60000047099155644000f6932a
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 3213058) c1259tlrl c1259tlrr
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1538281088689101425) c1259tll c1259tlr
noncomputable def c1259trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x55555600f3da85e964555803cf6a17a25555600f3da85e915555803cf6a17a55644a00f3da85e800095803cf6a17a55559e0003da6139644a8c000f6935a25644a00f3da85e802555803cf6a17a
noncomputable def c1259trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x55644a00000030fd555644f3da8552b25644a0000078ccd55912800001e3330095913cf6a154ac955644f3da8552b44a8d6000000240c00000000c41c903000256000003444d155644f3da8552b
noncomputable def c1259trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 673589960233715971) c1259trll c1259trlr
noncomputable def c1259trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x95553cf6a1556c000954f3da8555b2564553cf6a1556d559154f3da8555b45555600f693791d55555803da4de4700955600f693791d64555803da4de4725555600f693791c000024f3da8555b
noncomputable def c1259trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x55644a00f6937a3d155558000f3d16b5555560003cf45ac95912803da4de8f0095560003cf45ad645558000f3d16b2555553cf6a1556d155554f3da8555b5555553cf6a1556c955558000f3d16b
noncomputable def c1259trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1604782641052669275) c1259trrl c1259trrr
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 164378022567495) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1249018271134816334) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0xf3da0003da0003cf00000f0000c4000003000000), (unpackWindows 29 4 6 0x5912a355559e45559e25559e00959e59129e44a8d655555645555625555659155600955600025655555545555525555559155500955555645525645500025555559145559125559100959155644a25644a000009000000), c1259t⟩
theorem c1259tlll_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlll.values = true := by
  decide +kernel
theorem c1259tllr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tllr.values = true := by
  decide +kernel
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1604592909837932061) c1259tlll c1259tllr (by decide +kernel) c1259tlll_closed c1259tllr_closed
theorem c1259tlrl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlrl.values = true := by
  decide +kernel
theorem c1259tlrr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlrr.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 3213058) c1259tlrl c1259tlrr (by decide +kernel) c1259tlrl_closed c1259tlrr_closed
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1538281088689101425) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trll_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trll.values = true := by
  decide +kernel
theorem c1259trlr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trlr.values = true := by
  decide +kernel
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 673589960233715971) c1259trll c1259trlr (by decide +kernel) c1259trll_closed c1259trlr_closed
theorem c1259trrl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trrl.values = true := by
  decide +kernel
theorem c1259trrr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trrr.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1604782641052669275) c1259trrl c1259trrr (by decide +kernel) c1259trrl_closed c1259trrr_closed
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 164378022567495) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1249018271134816334) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 8454275217
noncomputable def c1260tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3000cc30c30330c03c300c0c33030000c30030300c00c30
noncomputable def c1260tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc300f0033c30cf00fcc33f300ccc33330c3cc000f0
noncomputable def c1260tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197424) c1260tlll c1260tllr
noncomputable def c1260tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc1cf30430c1cc3040cc1cfc0400c1cc0073c01ccc04c0c1
noncomputable def c1260tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc34330dccc343f0dcff07300d30f0733c133f073c0d
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1260tlrl c1260tlrr
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c1260tll c1260tlr
noncomputable def c1260trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333203ccb3fcd00cc83332333373ccd3033730cd0333733cd
noncomputable def c1260trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc033330ccc33300c38c30ecfcc8c00e33038cf0e
noncomputable def c1260trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1260trll c1260trlr
noncomputable def c1260trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303cc00f0303f0c0f33fcc000f033ccccf330fcf000f
noncomputable def c1260trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c0ccf3333cc3cfc3c3ccf0fc0c3cc30f03c3cc0cf
noncomputable def c1260trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 783) c1260trrl c1260trrr
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1260t⟩
theorem c1260tlll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlll.values = true := by
  decide +kernel
theorem c1260tllr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tllr.values = true := by
  decide +kernel
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197424) c1260tlll c1260tllr (by decide +kernel) c1260tlll_closed c1260tllr_closed
theorem c1260tlrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrl.values = true := by
  decide +kernel
theorem c1260tlrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrr.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1260tlrl c1260tlrr (by decide +kernel) c1260tlrl_closed c1260tlrr_closed
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trll.values = true := by
  decide +kernel
theorem c1260trlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trlr.values = true := by
  decide +kernel
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1260trll c1260trlr (by decide +kernel) c1260trll_closed c1260trlr_closed
theorem c1260trrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrl.values = true := by
  decide +kernel
theorem c1260trrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrr.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 783) c1260trrl c1260trrr (by decide +kernel) c1260trrl_closed c1260trrr_closed
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 21254275217
noncomputable def c1261tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc0cff00ffc00ff00cfc333f0c3fc303f0cf3c003f0cc3c00030c00c030f00f3c0c3f0
noncomputable def c1261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3403cd30f3730cd0fc373f0dcf334330dcff07300d33f0400c1303040fc10ff07330d
noncomputable def c1261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1261tll c1261tlr
noncomputable def c1261trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fcc0cf3333ccc03303c38cf0e303cf3f3203cc83f320ccc8cfcdcff340332cccc8c00e
noncomputable def c1261trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff03fff0fffc0ffcccff00ffcc3ff033ff00ff303fccf3f300fcc33f003ff0cff
noncomputable def c1261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c1261trl c1261trr
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1261t⟩
theorem c1261tll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tll.values = true := by
  decide +kernel
theorem c1261tlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlr.values = true := by
  decide +kernel
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1261tll c1261tlr (by decide +kernel) c1261tll_closed c1261tlr_closed
theorem c1261trl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trl.values = true := by
  decide +kernel
theorem c1261trr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trr.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c1261trl c1261trr (by decide +kernel) c1261trl_closed c1261trr_closed
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 23814275217
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f2cccc803f200cc833cd0ff3433320cc34c0c1cc0373001000c3003000307330d
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff033fc0ff3303fcccff033ccc033303cf3ff203fc83ff230038ccf3
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 777475217
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cbf00d0cc34c03200307300d000c30001cc004f00d
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf30f33c3cff0f3f00ccc0f33003bc00e300cc30f3
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1264M : Machine 4 := unpackMachine4 780675217
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc033230038c033cc034330d000c33001003070032
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 783875217
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xe30ccbc33200cc8f30dfcc3703320cc3700c1cc0373001000c0300100307330d
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03ccc033303cc00333003bc00ec00cc0cf3
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 2070275217
noncomputable def c1266tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48064b1d7a9e000080400000032014d9e0001436da60004cf000000000601367809c8a8ad9e02722a1ea48000201
noncomputable def c1266tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad9e001159535a933eb4dad6a4cfad36b5b1391d3dadb40267cc409b1391d3d4d6c4e474f409a933eb4d
noncomputable def c1266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334930153265) c1266tll c1266tlr
noncomputable def c1266trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3d40001e4ecf500004830000321d20d35b133e9eab3d4001389acf50004e3e026c4cfa7aab5b133e9ea
noncomputable def c1266trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6c0265feeb5ae7d3adb4d6c0265fec09ae7d3adb4db4027191eb6d009c64700139f4eb6d35ae7d3adb
noncomputable def c1266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41607509907) c1266trl c1266trr
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4cf804e009900c800100018000), (unpackWindows 13 3 5 0x56da4db55ad935b0136ad6a9ad409ad6cf4d9f67a80048000), c1266t⟩
theorem c1266tll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tll.values = true := by
  decide +kernel
theorem c1266tlr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlr.values = true := by
  decide +kernel
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334930153265) c1266tll c1266tlr (by decide +kernel) c1266tll_closed c1266tlr_closed
theorem c1266trl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trl.values = true := by
  decide +kernel
theorem c1266trr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trr.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41607509907) c1266trl c1266trr (by decide +kernel) c1266trl_closed c1266trr_closed
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 3350275217
noncomputable def c1267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c037f00d0c03400c1c0307300dc0007f030000073030000c030303c0c33001
noncomputable def c1267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c8c032fc33730cd3c3340032f033700cd30337f30dccc34f30d0033430cd
noncomputable def c1267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1267tll c1267tlr
noncomputable def c1267trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cf30f3303cc00f3c03cfc0f3300ccc00ef0038c33200ccb0332f0ccbc033
noncomputable def c1267trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c000f3f3cffcf3c003fccf30f3cf0cf3fc3cc0cf3333cf3cf3
noncomputable def c1267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1267trl c1267trr
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1267t⟩
theorem c1267tll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tll.values = true := by
  decide +kernel
theorem c1267tlr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlr.values = true := by
  decide +kernel
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1267tll c1267tlr (by decide +kernel) c1267tll_closed c1267tlr_closed
theorem c1267trl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trl.values = true := by
  decide +kernel
theorem c1267trr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trr.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1267trl c1267trr (by decide +kernel) c1267trl_closed c1267trr_closed
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 4630275217
noncomputable def c1268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d0cc3400c1c0304300d3c0c3f030000c03030cc0c33001
noncomputable def c1268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cd000c830cdcc334f0cdc0334c0cd3cc37f30d00337c0cd
noncomputable def c1268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1268tll c1268tlr
noncomputable def c1268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3f03ccc033003cf00f3f0cc8c00e00ccb033230ccbc00e
noncomputable def c1268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003ffcf30003f000f0f3cf3cf3c33ccccf3f33ccfcf3
noncomputable def c1268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1268trl c1268trr
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1268t⟩
theorem c1268tll_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tll.values = true := by
  decide +kernel
theorem c1268tlr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tlr.values = true := by
  decide +kernel
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1268tll c1268tlr (by decide +kernel) c1268tll_closed c1268tlr_closed
theorem c1268trl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268trl.values = true := by
  decide +kernel
theorem c1268trr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268trr.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1268trl c1268trr (by decide +kernel) c1268trl_closed c1268trr_closed
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 5910275217
noncomputable def c1269tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x90031181d2584400002835e31d00000e1144a2400001006961e00e8253089a7803a094c000000000c40189a4403a04ca0961100e81328a584403a04ca29611004813280000000000c0096110048132889a4401204ca0961e00e82530
noncomputable def c1269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0xa609546274000000310702a584403a02a540a583a09547902268e82551e6269100e80a9502268e813791402583a04de4502960e81379140a581204de4578c74000038e402581204de45022684813791402583a095479
noncomputable def c1269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301940495879737) c1269tll c1269tlr
noncomputable def c1269trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x258780120313e961e00480c4f009600003444d844a00000903000003107240c00009545e22761e30000e81d9844a0003a07669128000e81d800298255176269128000480980009825517620008a09549da9a78c0003a076
noncomputable def c1269trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x25527a62c00009545e2a761e30000e760d844a00039d8369128000e760da78c00039d8361e300004760c089a3a0951530008a0954697e269e00e80c4f2587803a0313e961e00e80c4f02960e825454da78c00011d83
noncomputable def c1269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 605410004831311) c1269trl c1269trr
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426928339230758) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0xe82500e80012082550000e0031000040000c0000), (unpackWindows 17 3 6 0x290008a269ea5878961e022680a58009622691a5844961169e31878c69129844a000240000), c1269t⟩
theorem c1269tll_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tll.values = true := by
  decide +kernel
theorem c1269tlr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tlr.values = true := by
  decide +kernel
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301940495879737) c1269tll c1269tlr (by decide +kernel) c1269tll_closed c1269tlr_closed
theorem c1269trl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269trl.values = true := by
  decide +kernel
theorem c1269trr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269trr.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 605410004831311) c1269trl c1269trr (by decide +kernel) c1269trl_closed c1269trr_closed
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426928339230758) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 8470275217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc37300dcf03430c1ccc0400c1cc30730010f0c33c30cc0c00030300c03030030c33c01
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c0fc003c0c0f033ccc333303cc000f300cc030e30c38c00e30334033233038cc33
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 9750275217
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc04c001cc0073c010f0c33c30000c03030cc0c00001
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303373c0d0cc3400cd0c037300dccc0400c1cc3043c0d
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330cccc0e30c38c03300cc8c00e0c0cb3032030c80c0e
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0303f0c0f0033c000f003ccc0f3033cf000f
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 11030275217
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x954470c593495a111c3164d00024c4de5874958f00000a0d0002400c45874025611c45a3d3ca240000100402556187115825685861c45600255118711580000000000c00958f0047112825684461c456000000000c401
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x31070200000c4de1c0a15a16186187185684461861c555a1618618710095987116a1555a10046187185684011861c555a10001187125685870c5934000961c45a5585684000461c555a111861871
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2565735650893) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4de1c9030095800033c4d63ca000009032555986187219685661861c86000003107240d685600461c862555846187218025661c3136a00958470c4da8000961c3136a2555801187219685611861c86
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x970c4d55b00959c31385ec025a61870c4700968461c311c959a11870c4725669861c311c9556618721335a159861c84cc95561187213325558011c84cd6856004721335a158461c84cc959a00470c47
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1891950119) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 391194211327014) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x31379861c11870011c61860461800461c31361c30470c0031000040000c0000), (unpackWindows 9 3 6 0x95a15a15895560095802552563d63ca000240000), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2565735650893) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1891950119) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 391194211327014) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 12310275217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd00307300d0cc343001000c03030cc0c33001
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f303cc0cf30003c003300cc8000e30038c033
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 14870275217
noncomputable def c1274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3400c1c0307300d3c0c3f030000c03030cc0c33001
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33430cdcc334f0cdc0334c0cd3cc37f30d00337c0cd
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1274tll c1274tlr
noncomputable def c1274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33ccc0f3f03cc0cf33003bc00ec0cc8c332f0cc8c033
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f000ff003f300fcfcf3f33cc3cf3cf3cffcf3
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1274t⟩
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tll.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlr.values = true := by
  decide +kernel
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trl.values = true := by
  decide +kernel
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 16150275217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x44a6d88133944025611e4dc4500958e793711400090031161d256440000283495914d478a0d00025e0c4587400000000c40100958e6204dc112890000040125645339e4ca000000000030000001351e0c009591004793280095846204dc0000051e0c401
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x5912a04d46dec959c00478d4f25671339e353c02560000d113591280000240c00000c41c903009594783444c959c4ce620360000204d47898959c0046203600001e0c41c09670d0001187959c3604ce61e40000003107025912800047899644a81339e6e
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40299189337) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x3988046204d479339e0047933980046204d46204e04ce7831000c40001147830000c0000), (unpackWindows 6 3 6 0x25670025625645644a000240000), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40299189337) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 21270275217
noncomputable def c1276tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0cf0c000f0303c00c30000c03030cc0c03c30
noncomputable def c1276tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc0cff00ffc333f000fc0c3f00cfc00ff0
noncomputable def c1276tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c1276tlll c1276tllr
noncomputable def c1276tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0403c10cf0400c1cf0073301cfc0730c1
noncomputable def c1276tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303343f0d003373c0d0ff073fc1cc034330d
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1276tlrl c1276tlrr
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1276tll c1276tlr
noncomputable def c1276trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00ecff34033203cc80fcd00f34c3cdccf34cfcd
noncomputable def c1276trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ccc33333cccc03330c380f0e33c38cc33
noncomputable def c1276trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1276trll c1276trlr
noncomputable def c1276trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fc0c3fc30ff003f30fcccff3000fcc03f
noncomputable def c1276trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1276trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1276trrl c1276trrr
noncomputable def c1276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1276trl c1276trr
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1276t⟩
theorem c1276tlll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlll.values = true := by
  decide +kernel
theorem c1276tllr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tllr.values = true := by
  decide +kernel
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c1276tlll c1276tllr (by decide +kernel) c1276tlll_closed c1276tllr_closed
theorem c1276tlrl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlrl.values = true := by
  decide +kernel
theorem c1276tlrr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlrr.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1276tlrl c1276tlrr (by decide +kernel) c1276tlrl_closed c1276tlrr_closed
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276trll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trll.values = true := by
  decide +kernel
theorem c1276trlr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trlr.values = true := by
  decide +kernel
theorem c1276trl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1276trll c1276trlr (by decide +kernel) c1276trll_closed c1276trlr_closed
theorem c1276trrl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trrl.values = true := by
  decide +kernel
theorem c1276trrr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trrr.values = true := by
  decide +kernel
theorem c1276trr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1276trrl c1276trrr (by decide +kernel) c1276trrl_closed c1276trrr_closed
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1276trl c1276trr (by decide +kernel) c1276trl_closed c1276trr_closed
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 22550275217
noncomputable def c1277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30730c1003073301cfc04c0c1cc0043c30cf0c33030000c03030030c33c01
noncomputable def c1277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdcc3373f0dccc343f0d00337300dcf03433c1cf30403c1ccf04330d
noncomputable def c1277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1277tll c1277tlr
noncomputable def c1277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cc0f0e33c38cc3300c38c00e3303b333200cc8333203cc8c30e
noncomputable def c1277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff333fcc33fc30fccc3f33cff003f300fcc3f3033ccccf3000fc0c3f
noncomputable def c1277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1277trl c1277trr
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1277t⟩
theorem c1277tll_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tll.values = true := by
  decide +kernel
theorem c1277tlr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tlr.values = true := by
  decide +kernel
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1277tll c1277tlr (by decide +kernel) c1277tll_closed c1277tlr_closed
theorem c1277trl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277trl.values = true := by
  decide +kernel
theorem c1277trr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277trr.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1277trl c1277trr (by decide +kernel) c1277trl_closed c1277trr_closed
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 23830275217
noncomputable def c1278tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc1cfcc33001003040f30000c03030cc0c03f30
noncomputable def c1278tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3033430cdcc3373f0d0cc37330d0fc3400cd
noncomputable def c1278tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1278tlll c1278tllr
noncomputable def c1278tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332ccf343fcdcff34fccd333343ccdcf33433cd
noncomputable def c1278tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c8ccf20f3c8f0f2303c830f2cc3c80cf2
noncomputable def c1278tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1278tlrl c1278tlrr
noncomputable def c1278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1278tll c1278tlr
noncomputable def c1278trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033300380fce33f383ff20cfcb33f203fcb3ff2
noncomputable def c1278trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccfcc0ff333fccc3f3033ccccf300fcc33f3
noncomputable def c1278trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1278trll c1278trlr
noncomputable def c1278trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3ff0cfc0f3fc3cff033f300ffc03f00cfcc33f
noncomputable def c1278trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fff33ff03ffcc3ff303fcccff00ffc33ff
noncomputable def c1278trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249663) c1278trrl c1278trrr
noncomputable def c1278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c1278trl c1278trr
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c1278t⟩
theorem c1278tlll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlll.values = true := by
  decide +kernel
theorem c1278tllr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tllr.values = true := by
  decide +kernel
theorem c1278tll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1278tlll c1278tllr (by decide +kernel) c1278tlll_closed c1278tllr_closed
theorem c1278tlrl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlrl.values = true := by
  decide +kernel
theorem c1278tlrr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlrr.values = true := by
  decide +kernel
theorem c1278tlr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1278tlrl c1278tlrr (by decide +kernel) c1278tlrl_closed c1278tlrr_closed
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1278tll c1278tlr (by decide +kernel) c1278tll_closed c1278tlr_closed
theorem c1278trll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trll.values = true := by
  decide +kernel
theorem c1278trlr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trlr.values = true := by
  decide +kernel
theorem c1278trl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1278trll c1278trlr (by decide +kernel) c1278trll_closed c1278trlr_closed
theorem c1278trrl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trrl.values = true := by
  decide +kernel
theorem c1278trrr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trrr.values = true := by
  decide +kernel
theorem c1278trr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249663) c1278trrl c1278trrr (by decide +kernel) c1278trrl_closed c1278trrr_closed
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c1278trl c1278trr (by decide +kernel) c1278trl_closed c1278trr_closed
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 25110275217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0c037300d0cc373001000c03030cc0c000c1
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fc0cf3000fc00f300cc8c00e300ccc0f3
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 793475217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc00f3303ccc00e00cc8000e300cc330d0c037300dcc0040030000043001003040032
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 8476675217
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3073001cf007330100cc03330000c00c30330c33330
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33373c0d0cc37330d0c037300dcc3040cc1cf3043c0d
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c38c00e33038030e0f0cb3c320c0cb3032030c80332
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c030fc0c3c00cf303cc0cf3330ccc333003ccccf3
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 21276675217
noncomputable def c1282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3073301cfc0730010ffc33ff0cf0040ff00cfc333f000fc000300c3c330f030fc0cff0
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3733cd03f3403cd0fc3730cd30f373c0dcc0343c0dcff0733c103f043fc10c034330d
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1282tll c1282tlr
noncomputable def c1282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ccccc3330ccccf0e30c380f0e300ccc00e00cc80f320f0c83032cc0c80c32cf0c8cc0e
noncomputable def c1282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff03fff0fffc0ffcc0ff00ffcc3ff003fcc03f330fcc3f3303cc0cf333fcf00ff
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1282t⟩
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tll.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tlr.values = true := by
  decide +kernel
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trl.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trr.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 8479875217
noncomputable def c1283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0733010f0073c013f0043001cc0043030000c0c030cc0c0f001
noncomputable def c1283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xe3003800cd303340332cc0373c0d0030430c1cc304330d
noncomputable def c1283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c1283tll c1283tlr
noncomputable def c1283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033cc0ccc30e000ccc0330f03b3c0ecc0380c0e33038030e
noncomputable def c1283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fc303c000fc003cc00f30cccc0f3330cc3c33cf0cc0cf3
noncomputable def c1283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c1283trl c1283trr
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c1283t⟩
theorem c1283tll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tll.values = true := by
  decide +kernel
theorem c1283tlr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlr.values = true := by
  decide +kernel
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c1283tll c1283tlr (by decide +kernel) c1283tll_closed c1283tlr_closed
theorem c1283trl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trl.values = true := by
  decide +kernel
theorem c1283trr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trr.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c1283trl c1283trr (by decide +kernel) c1283trl_closed c1283trr_closed
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 14879875217
noncomputable def c1284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc34f30dcc03400c1c0304330d3c007f030cc0073030000c030303c0c3f001
noncomputable def c1284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3323003b0332fc334033230cc830cdcc334c0cd0033700cdf0334f0cd
noncomputable def c1284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c1284tll c1284tlr
noncomputable def c1284trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3c33ccc0f33c0cff033f03ccc0330c0ccf00e0c03b300efc03b3033
noncomputable def c1284trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fc303f300ffc03fcc0fffcf3000ff3cf3f33cc3cf33f3cf003f
noncomputable def c1284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1284trl c1284trr
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1284t⟩
theorem c1284tll_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tll.values = true := by
  decide +kernel
theorem c1284tlr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tlr.values = true := by
  decide +kernel
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c1284tll c1284tlr (by decide +kernel) c1284tll_closed c1284tlr_closed
theorem c1284trl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trl.values = true := by
  decide +kernel
theorem c1284trr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trr.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1284trl c1284trr (by decide +kernel) c1284trl_closed c1284trr_closed
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 21279875217
noncomputable def c1285tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc033f0ccfc00ff0cc3c003f0000c000f00c3c0c3f0
noncomputable def c1285tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33301cf004fc010cc04f001cffc03001cc0043c01
noncomputable def c1285tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1285tlll c1285tllr
noncomputable def c1285tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc100f0733c103f0400c10fc073f013fc0730c1
noncomputable def c1285tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd00f34c3cdccf343f0dcc0373c0d0cc3730cd
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1285tlrl c1285tlrr
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c1285tll c1285tlr
noncomputable def c1285trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03b300e03038cc0e00038c00ecff34033203cc8300e
noncomputable def c1285trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc330c0cf3033030cc003330c380f0e33c38c033
noncomputable def c1285trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c1285trll c1285trlr
noncomputable def c1285trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f30fcccff3000fcc0f3cf0ccc33333ccc0cf3
noncomputable def c1285trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff30ffc0fffc3ffc03ff003ff00ff303ff03ff
noncomputable def c1285trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52287) c1285trrl c1285trrr
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1285t⟩
theorem c1285tlll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlll.values = true := by
  decide +kernel
theorem c1285tllr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tllr.values = true := by
  decide +kernel
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1285tlll c1285tllr (by decide +kernel) c1285tlll_closed c1285tllr_closed
theorem c1285tlrl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlrl.values = true := by
  decide +kernel
theorem c1285tlrr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlrr.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1285tlrl c1285tlrr (by decide +kernel) c1285tlrl_closed c1285tlrr_closed
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trll.values = true := by
  decide +kernel
theorem c1285trlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trlr.values = true := by
  decide +kernel
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c1285trll c1285trlr (by decide +kernel) c1285trll_closed c1285trlr_closed
theorem c1285trrl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trrl.values = true := by
  decide +kernel
theorem c1285trrr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trrr.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52287) c1285trrl c1285trrr (by decide +kernel) c1285trrl_closed c1285trrr_closed
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 2086275217
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33200ccb033230334f30dfcc37c0cd0cc3700c1cc0373001000c3303000307330d
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cf000fcf3cfccf30f3ccfcf3c33cfc0f3033ccc033300fbc03e303ccccf3
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 4646275217
noncomputable def c1287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0340c1c304cc133c0c0100c0c303cc0f01
noncomputable def c1287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc80320ccb33233343cdfc340cdc3373cd
noncomputable def c1287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1287tll c1287tlr
noncomputable def c1287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf33303cf0f30cfb33e03c803ec0fb033
noncomputable def c1287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc03c30f0fcf3f3003f30f
noncomputable def c1287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1287trl c1287trr
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tll_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tll.values = true := by
  decide +kernel
theorem c1287tlr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tlr.values = true := by
  decide +kernel
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1287tll c1287tlr (by decide +kernel) c1287tll_closed c1287tlr_closed
theorem c1287trl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trl.values = true := by
  decide +kernel
theorem c1287trr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trr.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1287trl c1287trr (by decide +kernel) c1287trl_closed c1287trr_closed
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 8486275217
noncomputable def c1288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c00330000c0c030cc0c0c330
noncomputable def c1288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0343cc1cf30730c1cc00400c10c3040cc1
noncomputable def c1288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1288tll c1288tlr
noncomputable def c1288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf8c03e00cf8c3cdccc34c0cd00f340332
noncomputable def c1288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333f00cf0333f000f303cc0cf3333cc00cf
noncomputable def c1288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1288trl c1288trr
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1288t⟩
theorem c1288tll_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tll.values = true := by
  decide +kernel
theorem c1288tlr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlr.values = true := by
  decide +kernel
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1288tll c1288tlr (by decide +kernel) c1288tll_closed c1288tlr_closed
theorem c1288trl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trl.values = true := by
  decide +kernel
theorem c1288trr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trr.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1288trl c1288trr (by decide +kernel) c1288trl_closed c1288trr_closed
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 14886275217
noncomputable def c1289tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3700c1cc0373001000c03030cc0c000c1
noncomputable def c1289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccbc0cd00ccb00cd3cc37f30d00334c0cd
noncomputable def c1289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1289tll c1289tlr
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00fffcf3000ff3cf3f33cc3cf33f3cf0cf3f03cc0cf3300cfc332300fbc03e303ccccf3
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1289t⟩
theorem c1289tll_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tll.values = true := by
  decide +kernel
theorem c1289tlr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tlr.values = true := by
  decide +kernel
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1289tll c1289tlr (by decide +kernel) c1289tll_closed c1289tlr_closed
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 17446275217
noncomputable def c1290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc37300d0cc37330dcc00400c1000c330303c0c300c1
noncomputable def c1290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc80332c0cc8c332cc334303230337c0cd0c3373032
noncomputable def c1290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c1290tll c1290tlr
noncomputable def c1290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3300ccc0f3f00f8303ecc0fbc0f3
noncomputable def c1290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff003ff00ff303ff003fcf3ccfcf3ff3ccc03f
noncomputable def c1290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1290trl c1290trr
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1290t⟩
theorem c1290tll_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tll.values = true := by
  decide +kernel
theorem c1290tlr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tlr.values = true := by
  decide +kernel
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c1290tll c1290tlr (by decide +kernel) c1290tll_closed c1290tlr_closed
theorem c1290trl_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290trl.values = true := by
  decide +kernel
theorem c1290trr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290trr.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1290trl c1290trr (by decide +kernel) c1290trl_closed c1290trr_closed
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 21286275217
noncomputable def c1291tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc00ff00cfc333f033fc330f000fc0c0f0000c330300c3c0c3f0
noncomputable def c1291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33403cd0cc343f0d303343fc1cff0733c10030433c103f07300d
noncomputable def c1291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1291tll c1291tlr
noncomputable def c1291trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cc0cf303cf8cf3e300cc033203cc8cfcdccf340fcdcff34c03e
noncomputable def c1291trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfffc0ffcc3ff03fff00ff303fcc03f33fcf003f003fc03ff
noncomputable def c1291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1291trl c1291trr
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c1291t⟩
theorem c1291tll_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tll.values = true := by
  decide +kernel
theorem c1291tlr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tlr.values = true := by
  decide +kernel
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1291tll c1291tlr (by decide +kernel) c1291tll_closed c1291tlr_closed
theorem c1291trl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trl.values = true := by
  decide +kernel
theorem c1291trr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trr.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1291trl c1291trr (by decide +kernel) c1291trl_closed c1291trr_closed
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 809475217
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc03e300ccc0f3cc034330d000c33001003040332
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 8492675217
noncomputable def c1293tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc03c30cf0c03330cc0c00c30000c0c0300c0c0cc30
noncomputable def c1293tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c1cfc0400c10c3073c010fcc33f30cc0073301
noncomputable def c1293tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c1293tlll c1293tllr
noncomputable def c1293tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0d0cc37330d0fc37300dcf30733c1cff073c0d
noncomputable def c1293tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c32ccf373fcdcc0c8cccd3033730cd033373ccd
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1293tlrl c1293tlrr
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1293tll c1293tlr
noncomputable def c1293trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ecf3cb33f2cffcb30f2ccccb3f320c3c83cf2
noncomputable def c1293trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf330ccccf33303ccc03300cf8c33e33cf8cc33
noncomputable def c1293trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c1293trll c1293trlr
noncomputable def c1293trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0303f0c0f3303f000f30fcccff30003cc00f
noncomputable def c1293trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3333c03cf30f3ccf0f30c3c0f0fc3c3cc0cf
noncomputable def c1293trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197391) c1293trrl c1293trrr
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1293t⟩
theorem c1293tlll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlll.values = true := by
  decide +kernel
theorem c1293tllr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tllr.values = true := by
  decide +kernel
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c1293tlll c1293tllr (by decide +kernel) c1293tlll_closed c1293tllr_closed
theorem c1293tlrl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlrl.values = true := by
  decide +kernel
theorem c1293tlrr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlrr.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1293tlrl c1293tlrr (by decide +kernel) c1293tlrl_closed c1293tlrr_closed
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trll.values = true := by
  decide +kernel
theorem c1293trlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trlr.values = true := by
  decide +kernel
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c1293trll c1293trlr (by decide +kernel) c1293trll_closed c1293trlr_closed
theorem c1293trrl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trrl.values = true := by
  decide +kernel
theorem c1293trrr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trrr.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197391) c1293trrl c1293trrr (by decide +kernel) c1293trrl_closed c1293trrr_closed
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 21292675217
noncomputable def c1294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3300103fc0cff00ffc0c3f00cfc330f0000c030f000fc333f0
noncomputable def c1294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34cfcd00f34c3cdccf34330d0fc373fc103f043fc1cc03730cd
noncomputable def c1294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1294tll c1294tlr
noncomputable def c1294trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ccc0f3300f80f3e33cfb33f20ffc80f32cc0c803320cfcb3ff2
noncomputable def c1294trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfffc0ffcc3ff03fff00ff303fcc03f30fcccff3003fc03ff
noncomputable def c1294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1294trl c1294trr
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c1294t⟩
theorem c1294tll_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tll.values = true := by
  decide +kernel
theorem c1294tlr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tlr.values = true := by
  decide +kernel
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1294tll c1294tlr (by decide +kernel) c1294tll_closed c1294tlr_closed
theorem c1294trl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trl.values = true := by
  decide +kernel
theorem c1294trr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trr.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1294trl c1294trr (by decide +kernel) c1294trl_closed c1294trr_closed
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 815875217
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ecc034330d00ccbf001000c330013c00400c1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33c0cff033303ccc033cc0f8f03efc0fb3033
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1297M : Machine 4 := unpackMachine4 4662275217
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc4010000146e7100496209d47673000002751b9e411289000004012a960011d9cc09620004767300000000000c0096110048d3282584675234ca0aa589d476730
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x25851d9d48125846751b2a7512a911d9d46144aa547675184025811d9d48144aa5476760f402581234e0450002400c4607400096e71181d44aa4476760f402585234e045
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164999758613005) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1880c76751d8e61129d9d48e9a960c00011d76a5831d9d475d9880c00011d8e44a7947673d48002476751b5e00001b9c41c09844a0001232644a7847673d48000976751762
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xaa5800474c9f2a962751d327c96209d48cc4f61129d9d479bd844a7673e97b0096146e7444c00009d45e427000003107240c00009c41c903009600003444c96200048cc4f
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426928339159299) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3213058) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x51d9c476751b9e75230048e751d00476751b76751b9c40031000040000c0000), (unpackWindows 8 3 6 0x44aa496202a960025825845844a000240000), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164999758613005) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426928339159299) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3213058) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 5942275217
noncomputable def c1298tllll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x41d4794ce3ae212b800021b8eb888ae000086e3ae07184c0021b8e8800000000000180048e1a002132e2800004c79534e8e1729800021b8eb8
noncomputable def c1298tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x1a28480000020040093f1e54d6b080000a479535bc4222b811e5338eb81d25f4794ce3ae1729811e5338eb884ae04794ce3ae0000131e54d6b08
noncomputable def c1298tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 21329777804938936) c1298tllll c1298tlllr
noncomputable def c1298tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x123a4c79535f3740093e6e3b084b50024fb38ec212d400012ce3b0848500004ca9ad5e1f4000126e3b084851238c04371d82640091c109973035000004a9a748094000012a6b5202500004800610707602e1a0000008010000000000c200448e1a00000140d00004cd6e907074000012a6b74851
noncomputable def c1298tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 86168313951946753) c1298tlll c1298tllr
noncomputable def c1298tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x7cb9480086e0474a4457299c7950174b9480086e04744c257299c795017cb94ca671e540602e53299c795013f095ca671e5404a445610dc795011309584371e5404fc25610dc795017cb9484371e540400979299c760e9123a4ca671e53e5d2e5210dc7950180b9484371e5405d2e53299c79501
noncomputable def c1298tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x338ec109094c05c00004363657017000010d8d870d140000426260000000061038080000135ba40e0230991000010d8d8fc2571e533811d80b94c794ce04744c2571e533811d74b94c794ce04744c2560021b811d3f09580086e0474a44560021b811d7cb94c794ce0474a44571e533811d
noncomputable def c1298tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 144930063666348317) c1298tlrl c1298tlrr
noncomputable def c1298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2278912647401) c1298tll c1298tlr
noncomputable def c1298trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x522338f2a6ab800984ce3ca9aae127e1338f2a6ab849f846e3ca9aae57017338f299a98009846e3ca9aae005221b8f2a6aba4be5cce3ca66a620e97338f299a99e3a5cce3ca66a6530171b8f299a9883a5c6e3ca66a678e971b8f299a9a4be5c6e3ca66a6570171b8f299a994c05cce3ca66a6
noncomputable def c1298trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x88ae000001171bd72980000045c6f84ae000001171bc7184c00004444f000004760e4a09c000131d82d3e3b1238c00084d317d5c05c000001a1330991000000684d4c05c000001a130000037481c480c0091cce3ca9b261c345000000480c000000c207120300000476084480c0091c000031a13
noncomputable def c1298trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 1292310180594) c1298trll c1298trlr
noncomputable def c1298trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0xa1b8ec2239c000211e54d74d70025e479535d35e12b80ce3ca5ccf88ae01b8f29733d72980ce3ca5ccf88ae0338f29733d729806e3ca5ccf127e14a671d5b0c01489299c756c30052204371d5b0c0091d2a6b792930026104371d5b0c49f8410dc756c3002614a671d5b0e12b806e3ca5ccf
noncomputable def c1298trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x1d25f338f2974dc01074ce3ca5d3712f1d338f2974dc4bc746e3ca5d37570174a671d4cac010746e3ca5d371d25f1b8f2974de4be5d299c7532b20e974a671d4cade3a5d299c7532b5301704371d4cac83a5c10dc7532b78e9704371d4cae4be5c10dc7532b5701704371d4cad4c05d299c7532b
noncomputable def c1298trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2804138674407) c1298trrl c1298trrr
noncomputable def c1298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2275884758135) c1298trl c1298trr
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 160283409537634) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 7 0x8f2a6b38f28dc795299c7086e3ca9ade3ca66ce3b0371d84d6e900043600213000c20000100000600000), (unpackWindows 33 3 7 0x2474900522093f0800985115c084ae02e53007497c004bc12f1d0020e95c05ca602e92f973c74b883a5c5222b3f0958984ae02e52f972974b948e3098c26440049f1238c000050000200048e123868e1a280001200000), c1298t⟩
theorem c1298tllll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tllll.values = true := by
  decide +kernel
theorem c1298tlllr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlllr.values = true := by
  decide +kernel
theorem c1298tlll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 21329777804938936) c1298tllll c1298tlllr (by decide +kernel) c1298tllll_closed c1298tlllr_closed
theorem c1298tllr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tllr.values = true := by
  decide +kernel
theorem c1298tll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 86168313951946753) c1298tlll c1298tllr (by decide +kernel) c1298tlll_closed c1298tllr_closed
theorem c1298tlrl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlrl.values = true := by
  decide +kernel
theorem c1298tlrr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlrr.values = true := by
  decide +kernel
theorem c1298tlr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 144930063666348317) c1298tlrl c1298tlrr (by decide +kernel) c1298tlrl_closed c1298tlrr_closed
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2278912647401) c1298tll c1298tlr (by decide +kernel) c1298tll_closed c1298tlr_closed
theorem c1298trll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trll.values = true := by
  decide +kernel
theorem c1298trlr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trlr.values = true := by
  decide +kernel
theorem c1298trl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 1292310180594) c1298trll c1298trlr (by decide +kernel) c1298trll_closed c1298trlr_closed
theorem c1298trrl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trrl.values = true := by
  decide +kernel
theorem c1298trrr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trrr.values = true := by
  decide +kernel
theorem c1298trr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2804138674407) c1298trrl c1298trrr (by decide +kernel) c1298trrl_closed c1298trrr_closed
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2275884758135) c1298trl c1298trr (by decide +kernel) c1298trl_closed c1298trr_closed
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 160283409537634) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 8502275217
noncomputable def c1299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc073001cf0043cf0cc3c00cf0cf3c0c330cf0c00330cc0c00030300c030300f0c030f0
noncomputable def c1299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd0fc373f0d0cc37300dcf037330d00f043cc1cf30730c10030430c10330733c1
noncomputable def c1299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c1299tll c1299tlr
noncomputable def c1299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33330ccc33333cf8033e30cf8c033300f8033203cc803cdcc3373ccd30f34cc3e
noncomputable def c1299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ccfc033c0ccf33c3ccc0f30c3c00cf0303f000f3003cc3f3033ccccf30003f0c0f
noncomputable def c1299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1299trl c1299trr
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1299t⟩
theorem c1299tll_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tll.values = true := by
  decide +kernel
theorem c1299tlr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tlr.values = true := by
  decide +kernel
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c1299tll c1299tlr (by decide +kernel) c1299tll_closed c1299tlr_closed
theorem c1299trl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299trl.values = true := by
  decide +kernel
theorem c1299trr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299trr.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1299trl c1299trr (by decide +kernel) c1299trl_closed c1299trr_closed
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 9782275217
noncomputable def c1300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f010cc07330100c043c01cf004c3010c0043cf0cf3c030f0000c000f0cc3c33001
noncomputable def c1300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3373ccd0fc34330dccc373f0d0f034300dcc03403c1cc3073cc1ccf073c0d
noncomputable def c1300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1300tll c1300tlr
noncomputable def c1300trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc333300cccc3330cf80c3e330f8cf3e000f8033203cc83c3230f340c32cf0c8c03e
noncomputable def c1300trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f0ccfc033ccf0f0033cc0cf3303cc3f33003c0cf3003ccc0f3333ccc30f
noncomputable def c1300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c1300trl c1300trr
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1300t⟩
theorem c1300tll_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tll.values = true := by
  decide +kernel
theorem c1300tlr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tlr.values = true := by
  decide +kernel
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1300tll c1300tlr (by decide +kernel) c1300tll_closed c1300tlr_closed
theorem c1300trl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300trl.values = true := by
  decide +kernel
theorem c1300trr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300trr.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c1300trl c1300trr (by decide +kernel) c1300trl_closed c1300trr_closed
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 11062275217
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x190e0935b13b1d7dad6c4ec75f6b5a93acb4d026a4eb2d3535a93acb4dadbe00131d40048064b1d0000000c805367800050d7a92000080400000001804d9e02762a2b6f809d8e0fe1e000080409b13b1d3d
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad6bd64eb6c09af593adb4d6bd64eb6eb6d009d647ad6c0277ecd36d009d6470013d64eb6c09b00037930000321d20edfc0000793ad6c4eb27aadfc0004ebe026c4eb27a935b13ac9eab3d4000120d35b009dfb3
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089423683238) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x4e93ac00c800100018000), (unpackWindows 12 3 5 0xadbf6fe2b5b26b6026d5ad535a81354d9f67a80048000), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089423683238) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 16182275217
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03400c1c0304300d3c3c3f0f0000c030f0cc3c33001
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf37c3cd0cf3733cd00f3703cdccc34f30dfcc34c3cd
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc033303cfc0f3f0cc8c03e00ccb033230ccbc03e
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fc00ffc03fcc0ffcf3ccfcf3333cfccf30f3cffcf3
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 21302275217
noncomputable def c1303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc33ff003fc033f0ccfc0cff000fc03cf0cf3c330f0000c030f0033c0c3f0
noncomputable def c1303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf34c3cdcc3343f0dcfc373ccd0cc373fc1cc0340fc10030403c10ff07330d
noncomputable def c1303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1303tll c1303tlr
noncomputable def c1303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcccff3033ccc033303ccccf303cf80f32300fb3fcd03f34cfcd00cc8cf3e
noncomputable def c1303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ffccfff30ffc03ffc0ffc0fffc33fcc0ff033fc00ff30cfccf3fc03fcccff
noncomputable def c1303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c1303trl c1303trr
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1303t⟩
theorem c1303tll_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tll.values = true := by
  decide +kernel
theorem c1303tlr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tlr.values = true := by
  decide +kernel
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1303tll c1303tlr (by decide +kernel) c1303tll_closed c1303tlr_closed
theorem c1303trl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trl.values = true := by
  decide +kernel
theorem c1303trr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trr.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c1303trl c1303trr (by decide +kernel) c1303trl_closed c1303trr_closed
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 22582275217
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10f30730010030430c1033c03cf0000c030f0cc3c33cf0
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cdcf337330d0fc373f0dccf07300d00f04c3c10cf04330d
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3e300cc033e30cf80f3e0fccb3f3230f34033203cc8c03e
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cff333fc00ffc03fc0cff300fcc33f033ccccf330fcccf3f
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 23862275217
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cdcc33403cd0cc340fc1cc0343f0dcc0043ff0cffc330f0000c030f003fc000c1
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f230fc833f2cc3c80f320c3c803f23ff343fcdcff340fcdccf34f3cd33f340332
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff303fcccff3033ccc033303ccc3f303ff8fff2300f83ff203fc8cff2cffc8cffe
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffff3ffc3fffc3fffc3ff03ffccfffc0fffc0ff00fff00ff300fc00ff303fcc3ff
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xfcc3300), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 25142275217
noncomputable def c1306tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d0cc3400c1cc034f00d3c3c3f0f0000c030f0cc3c33001
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cd00cc833cdccf34f3cd00f34c3cdcc334f0cdfc337c3cd
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1306tll c1306tlr
noncomputable def c1306trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f330fccf0f3fc3cc0cf3303cc30f3f00f8c033f00cf30f3
noncomputable def c1306trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fc00ffc03fcc0fffcfccc03f0cfcf33f33cfcfc03f
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1306t⟩
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tll.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlr.values = true := by
  decide +kernel
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trl.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trr.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 825475217
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d033043cc1cf30430c1000c330010030730c1
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3300ccc0f3033cc033eccc340332300f8c33e
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 8508675217
noncomputable def c1308tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c0cc300f0c33030000c0c0300c0c00c30
noncomputable def c1308tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3073f01003073c010fcc33f30cc0073301
noncomputable def c1308tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c1308tlll c1308tllr
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3340ccd3333430cd00334c0cdcc3343f0d0cc37330dcc0340cc1cf30733c1cf0373f0d
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1308tll c1308tlr
noncomputable def c1308trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fb3cf2300f80cf200cc830f2cc3c83cf2
noncomputable def c1308trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cccf33303cccc3330cf8cf3e300ccc333
noncomputable def c1308trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1308trll c1308trlr
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3ccf0f00f3c0f0fc0c3cc30fc3c3ccc0f0303f0c0fc003c03f330fcc000f3003c030f
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1308t⟩
theorem c1308tlll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlll.values = true := by
  decide +kernel
theorem c1308tllr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tllr.values = true := by
  decide +kernel
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c1308tlll c1308tllr (by decide +kernel) c1308tlll_closed c1308tllr_closed
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trll.values = true := by
  decide +kernel
theorem c1308trlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trlr.values = true := by
  decide +kernel
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1308trll c1308trlr (by decide +kernel) c1308trll_closed c1308trlr_closed
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 21308675217
noncomputable def c1309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f073001003043ff003fc0cff0cffc033f000fc0c3f00f3c000300c3c330f0cf3c333f0
noncomputable def c1309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcdccf340fcd00f343ccdcf334c3cd0c3343f0dcfc34330dcff07300dccc3730cd
noncomputable def c1309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1309tll c1309tlr
noncomputable def c1309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fccccf300fccc0f333cf8c033033ccc03e0f3cb3cf2cc3c8033203cc830f2033c80f3e
noncomputable def c1309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff03fff0fffc0ffcccff00ffcc3ff033ff00ff303fccf3f300fcc33f003ff0cff
noncomputable def c1309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c1309trl c1309trr
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1309t⟩
theorem c1309tll_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tll.values = true := by
  decide +kernel
theorem c1309tlr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tlr.values = true := by
  decide +kernel
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1309tll c1309tlr (by decide +kernel) c1309tll_closed c1309tlr_closed
theorem c1309trl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trl.values = true := by
  decide +kernel
theorem c1309trr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trr.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c1309trl c1309trr (by decide +kernel) c1309trl_closed c1309trr_closed
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 831875217
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03efc034330d00ccb300d000c3300100304f00d
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf0f3fc3cc30f3300cfc033303cf30f3
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 774291497
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cc100f3c01fc070f00fc333000c303003c33f0
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f30c38f0e30ccf0d0ccbfc10f04fc13034c0e
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 790291497
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0f33c383323038c3330340c1f307c0100c003cfc04f0d
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 793491497
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330ccf333038f0d0cc8f0e00340c1f307c0100c003cfc04c0d
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 796691497
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccc0e0cc800e3c38f0df304c0dfc0403000f3c010304032
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 806291497
noncomputable def c1315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dff04c0df0340c1fcf3c01fc07cc1
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1315tll c1315tlr
noncomputable def c1315trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbfcd3337ccd3f34332
noncomputable def c1315trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3f0ccf33fccccf3
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1315t⟩
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tll.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tlr.values = true := by
  decide +kernel
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trl.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trr.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 825491497
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccc3e03343323cf8c0d0307cc1f0040300cc003cfc04f0d
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 828691497
noncomputable def c1317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf007f01f0f033c00c003c30f0f3c
noncomputable def c1317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbccd3f37fcd3c37f0dff04c0df034ccd
noncomputable def c1317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1317tll c1317tlr
noncomputable def c1317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fe30fbc3e3cf8cfe
noncomputable def c1317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3f0ccf33fccccf3
noncomputable def c1317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1317trl c1317trr
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317tll_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tll.values = true := by
  decide +kernel
theorem c1317tlr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tlr.values = true := by
  decide +kernel
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1317tll c1317tlr (by decide +kernel) c1317tll_closed c1317tlr_closed
theorem c1317trl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317trl.values = true := by
  decide +kernel
theorem c1317trr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317trr.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1317trl c1317trr (by decide +kernel) c1317trl_closed c1317trr_closed
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 17414315217
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f073f00304cc103c30f000c3030ccc03f0
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0e03cc03f3cc8c0e3c34c320cc830e
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 2051131237
noncomputable def c1319tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc30ff0c0fc0f3f0fcfc0f0f0fc3c000f0000c30030c03c003f0
noncomputable def c1319tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c33cf0cf0c300f0cc3c30030cc0c33000cfffc0000cf0030c30c
noncomputable def c1319tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1319tlll c1319tllr
noncomputable def c1319tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f33cfcc3cf33f3cc03f3003ccc0f30f0ccc0333c0ccfc333c3cc
noncomputable def c1319tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1c3f0703c130f07c3c130307c0c1fff3000c1c030403c1
noncomputable def c1319tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1319tlrl c1319tlrr
noncomputable def c1319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1319tll c1319tlr
noncomputable def c1319trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff4f3fd3fcf7ff3d0cff7f33d0fcf7333df3f04333d3ccf73f3d
noncomputable def c1319trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333323ccc8c332f0cc83332ffff403320fff73ffd3fff70332
noncomputable def c1319trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1319trll c1319trlr
noncomputable def c1319trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3ffcc80cf3c33cc3f32cfcc8cf3203ccb0f32f3cc8ff32
noncomputable def c1319trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccfff33fcccf0f33f3ccf0333f0ccfcf3ccfcf3ff3cccccf
noncomputable def c1319trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1319trrl c1319trrr
noncomputable def c1319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1319trl c1319trr
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1319t⟩
theorem c1319tlll_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tlll.values = true := by
  decide +kernel
theorem c1319tllr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tllr.values = true := by
  decide +kernel
theorem c1319tll_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1319tlll c1319tllr (by decide +kernel) c1319tlll_closed c1319tllr_closed
theorem c1319tlrl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tlrl.values = true := by
  decide +kernel
theorem c1319tlrr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tlrr.values = true := by
  decide +kernel
theorem c1319tlr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1319tlrl c1319tlrr (by decide +kernel) c1319tlrl_closed c1319tlrr_closed
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1319tll c1319tlr (by decide +kernel) c1319tll_closed c1319tlr_closed
theorem c1319trll_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trll.values = true := by
  decide +kernel
theorem c1319trlr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trlr.values = true := by
  decide +kernel
theorem c1319trl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1319trll c1319trlr (by decide +kernel) c1319trll_closed c1319trlr_closed
theorem c1319trrl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trrl.values = true := by
  decide +kernel
theorem c1319trrr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trrr.values = true := by
  decide +kernel
theorem c1319trr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1319trrl c1319trrr (by decide +kernel) c1319trrl_closed c1319trrr_closed
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1319trl c1319trr (by decide +kernel) c1319trl_closed c1319trr_closed
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 3331131237
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30700c13c33030cccc333f0cc30030f0f0fc3c030f0000c30030cc3c3c00c
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fdf0ff403fd3ccf7f33dc0ff7c33d0ccf7033df0304033d30cf7333d
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c1320tll c1320tlr
noncomputable def c1320trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3c33ccf3320cccb3332fcccb033230ccbf3fdccff4f3fd00ccbc332
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33ffcf30333f3cf3f33cc3cf33f3cf0ccf
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trl.values = true := by
  decide +kernel
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 16131131237
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333d3ccf7f0cc00307c0c1fc3c3c00c000c300303c3c0f0cc
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cf30f3fcfcff00cc8f3320cff4f3fdfcff7f332
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1322M : Machine 4 := unpackMachine4 21251131237
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26ac7df912bcf006cc3c0000c7df912b1d80739b0ac76000e6c011d80739b0073c01b30f000031f7e248d54000143009d8003990aa940001430000000018052940000602aa500001804d5400014339ec00039b0
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1358806cdbd4d54000d8a635500036290012019367635e0d8ff5c0000000c806aa500036290038363fd7011a807354cac6a01cd53009a800354cac6ac7df912355000354cac6a000d53135e0d8ff5c
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75885411908) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x46a01b1eaa355006c7aa026a01b1ea800000643824d6239cebb63588e73aed4d5401b1eaa3588073aed001201cebb53588073aed073c01cd9840088e6cdbd4d6239b36f63588e6cdbdaf3c01cd9840088e73aed
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b1acd8f8f3026b363e3cc11acd8f8f38d62363ef5c0088d8fbd74d62363ef5c0004d8f8f3ac6a363e2ac09a8d8f8ab046a363e2ae35e0e6c7fa003839b1fe935e0e6c7fa0000321d20c0048d8fbd7
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962051483562) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428938669501) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1cc6c78e6c00d801900018000), (unpackWindows 16 3 5 0xaf3c0e7a35e26bc003958d411a81358d629ac4008c6aa4d5555280048000), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75885411908) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962051483562) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428938669501) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 25091131237
noncomputable def c1323tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f03cfc3fcf0c33c0fcf000fc0f0f0fc3c000f0000c30030c03c00cf0
noncomputable def c1323tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0cf3c33c30c00c33030c03c30000cc0030fff003fc30ff0fffc3c00c
noncomputable def c1323tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1323tlll c1323tllr
noncomputable def c1323tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cc3cf3003cc3f333fcccc0f300cccc3330f0ccc0333c0ccfc333cccc
noncomputable def c1323tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f040fc1f030403c1c0f07ffcc00307cfcc03f330fcc3ff3300c1
noncomputable def c1323tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1323tlrl c1323tlrr
noncomputable def c1323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1323tll c1323tlr
noncomputable def c1323trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffdcfff4f3fd0cff733fdfcff43f3dcfcf7333df3f04333dfccf7ff3d
noncomputable def c1323trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc80cf3c3ccbcf323fcc8f332fcccb0332ffff40332f0cc80f32
noncomputable def c1323trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1323trll c1323trlr
noncomputable def c1323trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcff00fff3cfffffcc3cff3f3ff0ff3f3fcffcf3f33ccfcf303fccfff3
noncomputable def c1323trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffff3ff03fff33fff0ffc33ff3cfff0fff
noncomputable def c1323trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197631) c1323trrl c1323trrr
noncomputable def c1323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1323trl c1323trr
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1323t⟩
theorem c1323tlll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlll.values = true := by
  decide +kernel
theorem c1323tllr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tllr.values = true := by
  decide +kernel
theorem c1323tll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1323tlll c1323tllr (by decide +kernel) c1323tlll_closed c1323tllr_closed
theorem c1323tlrl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlrl.values = true := by
  decide +kernel
theorem c1323tlrr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlrr.values = true := by
  decide +kernel
theorem c1323tlr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1323tlrl c1323tlrr (by decide +kernel) c1323tlrl_closed c1323tlrr_closed
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1323tll c1323tlr (by decide +kernel) c1323tll_closed c1323tlr_closed
theorem c1323trll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trll.values = true := by
  decide +kernel
theorem c1323trlr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trlr.values = true := by
  decide +kernel
theorem c1323trl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1323trll c1323trlr (by decide +kernel) c1323trll_closed c1323trlr_closed
theorem c1323trrl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trrl.values = true := by
  decide +kernel
theorem c1323trrr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trrr.values = true := by
  decide +kernel
theorem c1323trr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197631) c1323trrl c1323trrr (by decide +kernel) c1323trrl_closed c1323trrr_closed
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1323trl c1323trr (by decide +kernel) c1323trl_closed c1323trr_closed
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 8451131257
noncomputable def c1324tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f330cc3c0f0f00ccc33330000c3303000cc0f330
noncomputable def c1324tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30cf0c30330cccc30030c3f3c3fcf0cc030c30c
noncomputable def c1324tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1324tlll c1324tllr
noncomputable def c1324tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30304c0010030700c1cf330fccccc330f0ccfc333fccc
noncomputable def c1324tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333df00f4c33df0cf7ccc1033070cc133304c03d
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c1324tlrl c1324tlrr
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c1324tll c1324tlr
noncomputable def c1324trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f43cfdcf3f4fcfd033f4ccfdfccf4c0fdf03f7ccfd
noncomputable def c1324trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3320c0cb303200cc8f3fdf0ff433fdccff7f3fd
noncomputable def c1324trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1324trll c1324trlr
noncomputable def c1324trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3cff3320cccb33323ccc80cf3
noncomputable def c1324trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33ccccf3033fc0cf0333fcccf
noncomputable def c1324trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c1324trrl c1324trrr
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1324t⟩
theorem c1324tlll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlll.values = true := by
  decide +kernel
theorem c1324tllr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tllr.values = true := by
  decide +kernel
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1324tlll c1324tllr (by decide +kernel) c1324tlll_closed c1324tllr_closed
theorem c1324tlrl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlrl.values = true := by
  decide +kernel
theorem c1324tlrr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlrr.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c1324tlrl c1324tlrr (by decide +kernel) c1324tlrl_closed c1324tlrr_closed
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trll.values = true := by
  decide +kernel
theorem c1324trlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trlr.values = true := by
  decide +kernel
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1324trll c1324trlr (by decide +kernel) c1324trll_closed c1324trlr_closed
theorem c1324trrl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trrl.values = true := by
  decide +kernel
theorem c1324trrr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trrr.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c1324trrl c1324trrr (by decide +kernel) c1324trrl_closed c1324trrr_closed
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 21251131257
noncomputable def c1325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc330f3f03ffc3300c00fc033f0000c330303c3c333f0
noncomputable def c1325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c001003040fc10ff333fcc0cf3333cc3cf30ffcc
noncomputable def c1325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1325tll c1325tlr
noncomputable def c1325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff433fdccff40ffdf03f4c3fd0ccf43f3d303f7c3fd
noncomputable def c1325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fc0cf3003fcc0ffcc0c803320fff73ffd0c0c80f32
noncomputable def c1325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c1325trl c1325trr
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0x3f30fc300), c1325t⟩
theorem c1325tll_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tll.values = true := by
  decide +kernel
theorem c1325tlr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tlr.values = true := by
  decide +kernel
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1325tll c1325tlr (by decide +kernel) c1325tll_closed c1325tlr_closed
theorem c1325trl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trl.values = true := by
  decide +kernel
theorem c1325trr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trr.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c1325trl c1325trr (by decide +kernel) c1325trl_closed c1325trr_closed
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 777531277
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333dc000400c1fc0f7f00c000c3f0303c3c0f0cc
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf0f3fc3cc0332fc3f433fdf00cbc00e
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 783931277
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff4f3fdfccf4333dcccf433fd00307f0cc0c007f0f0000c0f0f03c33300c1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cf0cf3c00cc0cf3f33cf000ef003bc33200ccb0332000380033
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 790331277
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3d0307f0cf330c3df033cf03033c3000c0c30fcc0f0c
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303cf00ecc38cf3cccb0320cc8ffd33f7cfdfff70f2
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 793531277
noncomputable def c1329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c1329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf40c10004c01f00403d
noncomputable def c1329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1329tll c1329tlr
noncomputable def c1329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0c8332cccbffd33f7cfd3ff4032
noncomputable def c1329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf30ec038c0ef0380f3
noncomputable def c1329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1329trl c1329trr
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1329t⟩
theorem c1329tll_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tll.values = true := by
  decide +kernel
theorem c1329tlr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tlr.values = true := by
  decide +kernel
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1329tll c1329tlr (by decide +kernel) c1329tll_closed c1329tlr_closed
theorem c1329trl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329trl.values = true := by
  decide +kernel
theorem c1329trr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329trr.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1329trl c1329trr (by decide +kernel) c1329trl_closed c1329trr_closed
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 815931277
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fd00304333d0cff4f001000c0f0f03c333f001
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3cc0ccf033fc0ccf03ef00f8303ecc0fbf03e
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 822331277
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd3cf7f3d30f7ccc0307c3dfc33cf0f033f3000c3c3033c0ccc
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf33e03cfcf3c3c8332cccbffd0ff4ffdc0cb03e
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 825531277
noncomputable def c1332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33c0c3c33cf000c3c30fcc0c0c
noncomputable def c1332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3d0304cc1f307c3d
noncomputable def c1332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1332tll c1332tlr
noncomputable def c1332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb332c3cb032f3f4ffdfff4332
noncomputable def c1332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3ccf8f3efcf8cf3
noncomputable def c1332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1332trl c1332trr
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1332t⟩
theorem c1332tll_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tll.values = true := by
  decide +kernel
theorem c1332tlr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tlr.values = true := by
  decide +kernel
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1332tll c1332tlr (by decide +kernel) c1332tll_closed c1332tlr_closed
theorem c1332trl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trl.values = true := by
  decide +kernel
theorem c1332trr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trr.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1332trl c1332trr (by decide +kernel) c1332trl_closed c1332trr_closed
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 21251131297
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0cff40332033cc00c1000c0f0f03c330333d
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 771131337
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc000c
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffd0cc8f3df3300c130f4cfd
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 774331377
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33cccffc03f0cfc3c0cc3c3f3003c3c3000c3030ccc3cf0
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03ccc0e3ff43320c38c3d3cf43c10304cc13f04cfd
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 790331377
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f033f0cf333cf000c3c30fcc000c
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c380323cf4cfd3ff4332
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 793531377
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330001f030f0cfc33f30f3c3c3000c0c303cc0c0c
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f30cc800e3038cfd3ff4f3d00f4c3d03f4032
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 796731377
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfc33ccc0307cf000c3c30fcc3c0c
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c3833233f4ffd00c800e
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 822331377
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333f0c0333cf000c3c30fcc3c0c
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8ffd30f4f3d33f4332
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 825531377
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f0cfc33cccf3c0c0c00c3c30fcc3c0c
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f8c3e3cf8ffd3cf40fd33f4332
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 828731377
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e03f80f30cc83f23cf4cfd3ff4c3e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 9731131397
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330001f030f0cfc33f30f3c3c3000c0c303cc0c0c
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0cc80f3003ccfd3ff4f3d00f4c3d03f4032
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 22531131397
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f0cfc33cccf3c0c0c00c3c30fcc3c0c
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03cc03f30fcffd3cf40fd33f4332
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 774331457
noncomputable def c1344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c30f0f3c333000c3030f0c3f30
noncomputable def c1344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f007f010307cfcffc3c3cfcf3ffc
noncomputable def c1344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c1344tll c1344tlr
noncomputable def c1344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d33f4c3d0f04fc1ff07c3d
noncomputable def c1344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0efc3bc0efff4332303830e
noncomputable def c1344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1344trl c1344trr
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344tll_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tll.values = true := by
  decide +kernel
theorem c1344tlr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tlr.values = true := by
  decide +kernel
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c1344tll c1344tlr (by decide +kernel) c1344tll_closed c1344tlr_closed
theorem c1344trl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344trl.values = true := by
  decide +kernel
theorem c1344trr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344trr.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1344trl c1344trr (by decide +kernel) c1344trl_closed c1344trr_closed
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 790331457
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc1fc040c1f007cfc3004f01f0f003c30f3f3000c3c30f3c3f3c
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f3f03800e3038f0efff7cfd3ff7f3df0f4f3d33f4332
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 793531457
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc1fc040c1f3f0f3cfcf3c0130f3f30f3c3c3000c0c303cc3c3c
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33c3bf0e303bffd0ccbc0ef3f40fd33f4f3d30f7c3dfcf4ffd
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 796731457
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40c1f007f01f307c3cfcf3f3000c3c30f3c3cfc
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e03cfc0e0038c0e3c3bffd00cbcfdfcf4cfd3ff4332
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 822331457
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1f307c0133f3cfcfc07c3cfcf3f3000c3c30f3c00fc
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e0cc8c3e3cfbcfd3ff7f3df0f4f3d33f7ffd
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 825531457
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf304c3dfc07cfcf0040c13cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e0cc8c3e3cfbcfd3ff40fd3cf7f3d33f7ffd
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 828731457
noncomputable def c1350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7fc1fc040c1f304c3d
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1350tll c1350tlr
noncomputable def c1350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f8332f3f4ffdfff43f2
noncomputable def c1350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cc3fe03f8cfef3f8ffe
noncomputable def c1350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1350trl c1350trr
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tll.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tlr.values = true := by
  decide +kernel
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350trl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350trl.values = true := by
  decide +kernel
theorem c1350trr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350trr.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1350trl c1350trr (by decide +kernel) c1350trl_closed c1350trr_closed
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 783931477
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fd0cff733fdcccf700c10ccf7f33dcc007f0fc0c007f0f0000c0f0f03c3f000c1
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3f33ccfcf3033cf0033f00cf0cf3fc03b000ef003bc33200ccb0332000380033
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 809531477
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e033cc33fd00cc8f03efc00400c1000c0f0f03c3f0333d
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 815931477
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cc0cf300cc8f03efc0f800c10ccf4f0fc000c0f0f0fc00433fd
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 822331477
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf30cff40332fc0f800c1000c0f0f03c3f0333d
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 828731477
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203fc8333d0cff43ffd3cff0fffc000c0f0f03c3f000c1
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf303fcc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 21251131497
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f0cff40332033cc00c1000c0f0f03c3f0333d
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 25091131497
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332033cc333d0cff43ffd3cff0fffc000c0f0f03c3f000c1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3fffc0fcf0fffc3fff3ff
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 771131537
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfd3ff43320f04c3d3ff3ffc0304f3d
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 790331577
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f33ff433230f4f3d33f40f2
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 793531577
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfcf0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03cccce00c83320f38cfd0ff433d0304c3d3cf4ffd
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 796731577
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38cce3f380323cf4cfd3ff4332
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 822331577
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3f3cf3f03fcf3c3ff000c3c30fcc3c3c
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f33ff433230f4f3d33f43f2
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 825531577
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03cc33233f83fe33f43fd0f04c3d3cf4ffd
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 828731577
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ff80f30cc83f23cf4cfd3ff4cfe
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 8451131597
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0cc80f3333ccfd0304c3d3cf4ffd
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 9731131597
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfcf0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0f300c8332333ccfd0ff433d0304c3d3cf4ffd
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 21251131597
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3f3cf3f03fcf3c3ff000c3c30fcc3c3c
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03cc3f333fcffd30f4f3d33f4332
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 22531131597
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc33203cccff33f43fd0f04c3d3cf4ffd
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 774339217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133073f0f007f0103c30f000c3030ccc03f0
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0e0c38f0e30f4f3d0f04fc1ff04332
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 8457539217
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c1c307c0100c0330c007301
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf323cf4c320cc8c0e
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 21257539217
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c307cc1f00730100c03f0c007f01
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e3c380f330c8332ff04c3d3cf4f32
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 790339237
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc33230f4f3d303bf01030400c00c0330f007cc1
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 790339257
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e00c8c3d3cf43320304301fc0400100c000cf007cc1
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 790339277
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc3323cf403230380c1f307c0100c000cfc04c3d
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 790339297
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c13307c0100c000c3004f01
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c380330cccc0e3cf4332003830e
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 790339337
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f33cf433230380c1f307c0100c000cfc04c3d
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 790339357
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380f30cc8f3d00c8c0ef307f01030400100c000cf004c3d
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 790339377
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc3323cf403230380c1f307c0100c000cfc04c3d
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 790339397
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0e00cc00e3cf4332303bcc1fc040c1f0040300030c013c04c3d
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 790339437
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e03f4c3d3cf43320307c01fc04f3000c0c3000f3cc1
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 790339457
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e0cc8c3d3cf400e0304f01fc04c0100c003cf007cc1
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 790339497
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0f33c383323038c3330f40c1f307c0100c003cfc04f3d
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 790339537
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e3cf7fc130f4332f307f01030403c00c00f0f0043c1
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 790339557
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f33cf433230380c1f307c0100c003cfc04c3d
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 790339577
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0307c01fc07cc13cf3c3c0cf003c00c033030f3f3c
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccccefc380cef338c0ef038332fcf4cfd03c8f0e
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 790339597
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f33cf433230380c1f307c0100c003cfc04c3d
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 793539217
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307c0100c00013004f01
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c3833230f4f3d00c800e
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 796739217
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc00e00c8332303bcc130f7f0100c3c010304f3d
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 2079939217
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003cc0e3cf43323c380c1f307c0100c0330fc04c3d
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8479939217
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f0cc8c0e3c3bcc130f7f0100c3c010304f3d
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 21279939217
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380f30cc8c3d3cf4c0e0f040c1f307c0100c00f0fc07fc1
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 822339237
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c300ccf0043f000c033003c000c
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf8c3df3043c1ff04f3d
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 822339257
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f07f010304cc13007c0100c00f00330f01
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cc03e30f833e0cf4f3dff0403d30f4332
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 822339277
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1f307c0100c00f00333f01
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e3cf803e30f4f3d0cc8c3e
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 822339337
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc33230f4f3d30fbf0103040cc00c0330f007cc1
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 822339357
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8f3d00c8c3ef307f010307c0100c00cc0c04c3d
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 822339377
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f33cf433230f80c1f307c0100c00ccfc04c3d
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 822339397
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f307c0100c00f00333f01
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cf8f3e0ccc332ff04c3d3cf4c3e
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 822339437
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f3f00fc33f3c013cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80f3f0f833230f8f3e3ff4cfdf3f4f3d30f7c3dfcf7ffd
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 822339457
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f33cf433230f80c1f307c0100c00fcfc04c3d
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 822339477
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f33cf433230f80c1f307c0100c00fcfc04c3d
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 822339537
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e3cf7fc130f4332f307f0103040fc00c03f0f0043c1
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 822339557
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8c3d3cf4c3e0f040c1f307c0100c00fcfc07fc1
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 822339577
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7fc130f7cc1fc040c10f07ffc0ff0ffc33f00300fc00fcf3f3c01
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffe03cc3fe3cfbf3e3ff8c3e0cc83f23ff7f3d33f7cfdfff7c3e
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 825539217
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbcc130f7f0100c3c010304f3d
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 828739217
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f4f3dfcf7cfd30f7cc1ff07f0100c3c010307c3d
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccffef3f83fefffbf3e03fbc3e0fc8c3e3cf8cfe
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 8511939217
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e3cf43323cf80c1f307c0100c0330fc04c3d
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 21311939217
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80f30cc8c3d3cf4c3e0f040c1f307c0100c03f0fc07fc1
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 2051147237
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc03030ccc303f000c033003c000c
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f73c130f70c10f333cc03043c1
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fccbcf2ffcb332fcf7c320cc8f32
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3f0cf33cfcf3033cccf
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 2051147257
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30103330cc000430c00c000cc03330c
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323cf7f3d00cbc3dc30403d30f433d
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f333cbcf203ccf32f0c8332cccbf32
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff3cc0cfc33fccf
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 2051147297
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc8f0f2c0ccbf33d00cc8c332cccf700c10ccf7c0cc000c0c0cc00304f33d
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cfff3cf000fccf3c3cf3cf3ccccf3033cf0cf3f33ccfcf3
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 2051147377
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c130f4f3d0c3330c00c000cc0330cc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333ff32f0c83323ccbcf2
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 3366347217
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd303f430fdcc3f400c1000c0f030fc0c0333d
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3c0cf30cf3cf03e00cc8f0f2cc0fbf03e
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 5894347217
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003bf0f20003bc332c0cc8c3323c3cbf33dcccf4f33dc030400300c00400c10ccf40332
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cf3f3cc3cf3cf3ccccf3033cf0cf3f33cffcf3
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
