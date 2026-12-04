import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2292M : Machine 4 := unpackMachine4 110931437
noncomputable def c2292tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c330f003cc0ff30ffcc3f0303ccc33030000c3c0303c0c3f330
noncomputable def c2292tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc333f03cfc3f3f03f3c3fcf0fc3c03cf0cf3c033f0
noncomputable def c2292tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c2292tlll c2292tllr
noncomputable def c2292tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf00f3c0ccf3333c3ccf3f03c00cf3303cfffc3c03c3c0f3c33c
noncomputable def c2292tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cfc3f3f0f0fcfc3f3ccfcffcf3c0fc0fcf33f3c3fcf330fc
noncomputable def c2292tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c2292tlrl c2292tlrr
noncomputable def c2292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2292tll c2292tlr
noncomputable def c2292trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3040cc1ffff000c13c307cffccfff0f3fcf0ff333fcfcff0fffc
noncomputable def c2292trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cd0cf34fccdff33403cdfc3343ccd0c33730cd3c3373ccd
noncomputable def c2292trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2292trll c2292trlr
noncomputable def c2292trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c8f03efff3403320c3c83fcdcff340fcd3cf37f3cdf3f34ffcd
noncomputable def c2292trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c3fff0ff0c33f30ffcc33fcfbf003cccf8f33efccf8f0c3
noncomputable def c2292trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2292trrl c2292trrr
noncomputable def c2292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c2292trl c2292trr
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c2292t⟩
theorem c2292tlll_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlll.values = true := by
  decide +kernel
theorem c2292tllr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tllr.values = true := by
  decide +kernel
theorem c2292tll_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c2292tlll c2292tllr (by decide +kernel) c2292tlll_closed c2292tllr_closed
theorem c2292tlrl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlrl.values = true := by
  decide +kernel
theorem c2292tlrr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlrr.values = true := by
  decide +kernel
theorem c2292tlr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c2292tlrl c2292tlrr (by decide +kernel) c2292tlrl_closed c2292tlrr_closed
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2292tll c2292tlr (by decide +kernel) c2292tll_closed c2292tlr_closed
theorem c2292trll_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trll.values = true := by
  decide +kernel
theorem c2292trlr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trlr.values = true := by
  decide +kernel
theorem c2292trl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2292trll c2292trlr (by decide +kernel) c2292trll_closed c2292trlr_closed
theorem c2292trrl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trrl.values = true := by
  decide +kernel
theorem c2292trrr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trrr.values = true := by
  decide +kernel
theorem c2292trr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2292trrl c2292trrr (by decide +kernel) c2292trrl_closed c2292trrr_closed
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c2292trl c2292trr (by decide +kernel) c2292trl_closed c2292trr_closed
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 110939437
noncomputable def c2293tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de4000eae16b5806eab892d6000eae2379000058c5ad6000eae2f258003ab892d60001632f2580001805ad600016316b58000180000000006022d4000018092d60000602f25800058c
noncomputable def c2293tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24b5d5ceab8bc97573aae237939ceab892d6e73aae2f25b9ceab85ad7573aae2f258dceab88de4373aae16b58dceab8bc9601baae2379006eab892d6373aae16b5b9ceab8
noncomputable def c2293tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522622651064) c2293tllll c2293tlllr
noncomputable def c2293tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ad601d6ae24b58075ab8bc975abaae16b5d6aeab892d75abaae237956aeab8bc96eabaae16b5baaeab892d6eabaae2f258eaeab85ad63abaae24b58eaeab88de43abaae23793aaeab8
noncomputable def c2293tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f25d5d5ab88de55756ae16b5d5d5ab8bc96e756ae237939d5ab892d75756ae23790dd5ab85ad6e756ae24b58dd5ab88de401d6ae16b58dd5ab8bc963756ae24b5b9d5ab8
noncomputable def c2293tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239882218168) c2293tllrl c2293tllrr
noncomputable def c2293tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437752351416) c2293tlll c2293tllr
noncomputable def c2293tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x92d6000d752f2580035d48de55ad6ae24b5d6b5ab8bc975ad6ae16b580035d48de4ead6ae24b5bab5ab8bc96ead6ae23790eb5ab892d63ad6ae2f258eb5ab85ad6ead6ae16b5d6b5ab8
noncomputable def c2293tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x237939ce5d45ad757397524b5b9ce5d48de437397516b5b9ce5d4bc96e7397516b58dce5d492d63739752f25806e5d45ad601b97524b5806e5d48de401b9752f258dce5d4
noncomputable def c2293tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437662389716) c2293tlrll c2293tlrlr
noncomputable def c2293tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc975ab975237956ae5d45ad75ab9752f25baae5d48de4eab97524b5d6ae5d45ad6eab9752f258eae5d48de43ab97516b58eae5d4bc97573975237955ce5d492d63ab97524b5baae5d4
noncomputable def c2293tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16b5d5d55d492d75755752f25b9d55d45ad6e7557524b5b9d55d48de4e7557524b58dd55d4bc96375575237900755d492d601d5752f2580755d45ad637557523790dd55d4
noncomputable def c2293tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560550004180) c2293tlrrl c2293tlrrr
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522712171988) c2293tlrl c2293tlrr
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560564947640) c2293tll c2293tlr
noncomputable def c2293trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de55ad5750000000320192d75ad57523793ab55d45ad75ad5752f25d6b55d492d6ead57523790eb55d45ad6ead57524b58eb55d48de557557516b58eb55d4bc963ad5752f25bab55d4
noncomputable def c2293trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23790dce72d5ad6e739cb64b58dce72d8de401b9cb56b58dce72dbc963739cb56b5806e72d92d601b9cb6f25800372d5ad6000dcb64b5800372d8de4000dcb6f25806e72d
noncomputable def c2293trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036831964193) c2293trlll c2293trllr
noncomputable def c2293trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc96eab9cb63793aae72d5ad6eab9cb6f258eae72d8de43ab9cb64b5baae72d5ad63ab9cb6f25d5ce72d8de55739cb56b5d5ce72dbc96e739cb637939ce72d92d75739cb64b58eae72d
noncomputable def c2293trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16b5b9d572d92d6e755cb6f258dd572d5ad63755cb64b58dd572d8de43755cb64b5807572dbc9601d5cb637956ae72d92d75ab9cb6f25d6ae72d5ad601d5cb6379007572d
noncomputable def c2293trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560640415533) c2293trlrl c2293trlrr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522682812205) c2293trll c2293trlr
noncomputable def c2293trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de4ead5cb56b5d6b572d92d6ead5cb63790eb572d5ad6ead5cb6f25bab572d92d63ad5cb637955d572d5ad63ad5cb64b5d5d572d8de4e755cb56b5d5d572dbc975755cb6f258eb572d
noncomputable def c2293trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1bb9d5c493c6f5757124f1b8075c493c6eeabb124f1bd6aec493c6e3757124f1bb9cec493c6f573b124f1b806ec49bc975ad5cb637956b572d3c6e373b124f1b8eaec49
noncomputable def c2293trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522713118509) c2293trrll c2293trrlr
noncomputable def c2293trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c5a000100cf1b800396301e2eae2f78078d5d8bde01e23ae2f78078d6b8bde01e23762f78003800389201e201e2ed800000643823c6eead7124f1bd6b5c4901e20001a38078b9d8bde
noncomputable def c2293trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1bbab59633c6f5ad658cf1bd5d59633c6e375658cf1bb9d59633c6e3ad658cf1bbaae9633c6f5aba58cf1bd5ce9633c6e373a58cf1bb9ce9633c6e3aba58cf1b8075963
noncomputable def c2293trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038174579043) c2293trrrl c2293trrrr
noncomputable def c2293trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038189550665) c2293trrl c2293trrr
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239942379309) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239971739092) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xad6aead475ad5d573aa375403ad6ae755c3abaae739ce1b9c01b80018000), (unpackWindows 9 3 5 0x1e378de403c4f16de4b92d6b5ac0038000), c2293t⟩
theorem c2293tllll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tllll.values = true := by
  decide +kernel
theorem c2293tlllr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlllr.values = true := by
  decide +kernel
theorem c2293tlll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522622651064) c2293tllll c2293tlllr (by decide +kernel) c2293tllll_closed c2293tlllr_closed
theorem c2293tllrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tllrl.values = true := by
  decide +kernel
theorem c2293tllrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tllrr.values = true := by
  decide +kernel
theorem c2293tllr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239882218168) c2293tllrl c2293tllrr (by decide +kernel) c2293tllrl_closed c2293tllrr_closed
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437752351416) c2293tlll c2293tllr (by decide +kernel) c2293tlll_closed c2293tllr_closed
theorem c2293tlrll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrll.values = true := by
  decide +kernel
theorem c2293tlrlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrlr.values = true := by
  decide +kernel
theorem c2293tlrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437662389716) c2293tlrll c2293tlrlr (by decide +kernel) c2293tlrll_closed c2293tlrlr_closed
theorem c2293tlrrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrrl.values = true := by
  decide +kernel
theorem c2293tlrrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrrr.values = true := by
  decide +kernel
theorem c2293tlrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560550004180) c2293tlrrl c2293tlrrr (by decide +kernel) c2293tlrrl_closed c2293tlrrr_closed
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522712171988) c2293tlrl c2293tlrr (by decide +kernel) c2293tlrl_closed c2293tlrr_closed
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560564947640) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trlll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trlll.values = true := by
  decide +kernel
theorem c2293trllr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trllr.values = true := by
  decide +kernel
theorem c2293trll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036831964193) c2293trlll c2293trllr (by decide +kernel) c2293trlll_closed c2293trllr_closed
theorem c2293trlrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trlrl.values = true := by
  decide +kernel
theorem c2293trlrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trlrr.values = true := by
  decide +kernel
theorem c2293trlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560640415533) c2293trlrl c2293trlrr (by decide +kernel) c2293trlrl_closed c2293trlrr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522682812205) c2293trll c2293trlr (by decide +kernel) c2293trll_closed c2293trlr_closed
theorem c2293trrll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrll.values = true := by
  decide +kernel
theorem c2293trrlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrlr.values = true := by
  decide +kernel
theorem c2293trrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522713118509) c2293trrll c2293trrlr (by decide +kernel) c2293trrll_closed c2293trrlr_closed
theorem c2293trrrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrrl.values = true := by
  decide +kernel
theorem c2293trrrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrrr.values = true := by
  decide +kernel
theorem c2293trrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038174579043) c2293trrrl c2293trrrr (by decide +kernel) c2293trrrl_closed c2293trrrr_closed
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038189550665) c2293trrl c2293trrr (by decide +kernel) c2293trrl_closed c2293trrr_closed
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239942379309) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239971739092) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 110947437
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f3040cdc3340c1c304c3000c3030c0f0cc1
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc03f0f833efcc8cf2f3cb33e
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 110971437
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf3070c133040fdf0f303c30f0c3000c3030f0c00c1
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cfbc03f0f8cf2f3c8f320ccb332fcc833e
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 110979437
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0cc8c3d3307cc103f7c010304c3000c3030c0f30c1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30ff3eccf8f3ef00cc3ef0f8cf23ccbf32f3c833e
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 110987437
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f3040fdc3f40c1c304c3000c3030c0f0cc1
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3ef00fc3e0cfbcf2fcc8cf230fb33e
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 111011437
noncomputable def c2298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f3f3f0f00f3f030000c3c030cc0c0f3f0
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff03ffc3fff3f3fcfc3f033fc3cff00ffc
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2298tll c2298tlr
noncomputable def c2298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff43ffd3fff4f0fd3c307f0c1f03f7f0fd
noncomputable def c2298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ff0033c30cf33e0c3c8f03e0ccfbf33e
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2298t⟩
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tll.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlr.values = true := by
  decide +kernel
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trl.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trr.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 111019437
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a000eaf2379006fabcbcaa000eaf2b5a800058c8de4000eaf255a8003abcbcaa0001632b5580001808de40001632f258000180000000006022d400001809556000060255a800058c
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf168003c218de4000deb6b5abdefabcbcaaf7beaf255abdefabc0000000c80655a8defabcad6a37beaf23790defabc956a01beaf2b5a806fabcbcaa37beaf23793defabc
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241224370876) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a37bdf563793def7d5bcaa37bdf56b5a806f7d58de437bdf5655a8def7d5bcaa01bdf54f1bbdefc498de401bdf54f1b806fc49956a000deb6b5a80037ad3c6e37bf12655a806f7d5
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1b8def9633c6ef7be58cf1b800396301e2f7e2f78f1680004033c6e01be58c003800389201e201e2ed80000064382956af7bdf56b5abdef7d501e20001a380788df8bde
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241288857557) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241223927725) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3def1bde01bc0018000), (unpackWindows 9 3 5 0x1e37ad6b2ad6f2ac6f201e278b40038000), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241224370876) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241288857557) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241223927725) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 110883457
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f304332ccc80c1c30703c00c30303004cc1
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcf8c03f00c33eccfb03ef3c803ef0f8f3e
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 110883477
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbcc130cbc3203070c100c3030c0f0cc1
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc03f0f833efcc8cf2f3cb33e
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 110883497
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbcc10ccb33203070c100c3030c0f0cc1
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3ccf8f3ef3cbc3e0cfbf3e
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 110899537
noncomputable def c2303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040010307cf000c303033c303c
noncomputable def c2303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f370cdf30400d03343cd
noncomputable def c2303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2303tll c2303tlr
noncomputable def c2303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8332c0c8c32f0cb332
noncomputable def c2303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf3ef0f833eccfbf3e
noncomputable def c2303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2303trl c2303trr
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2303t⟩
theorem c2303tll_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tll.values = true := by
  decide +kernel
theorem c2303tlr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tlr.values = true := by
  decide +kernel
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2303tll c2303tlr (by decide +kernel) c2303tll_closed c2303tlr_closed
theorem c2303trl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303trl.values = true := by
  decide +kernel
theorem c2303trr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303trr.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2303trl c2303trr (by decide +kernel) c2303trl_closed c2303trr_closed
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 110979537
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd3307cc1f0f703cf004cf000c3030f3c00c1
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3ef00cc3ef0f83323ff7ffd33c833e
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 110883557
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc33cfbc3e0cfbf3e0cc8cc1f30703c00c30300304cf2
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 110883577
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330cf3ef0f833efcf8cf2f3043320304030c0c303c3307cf2
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 110883597
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc33cfbc3e0cfbf3e0cc8cc1f30703c00c30300304cf2
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 174883217
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc8cf2f0f8c3200c30010307c32
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 238883217
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0333c8f32fccbcf20cc8c32f0cb0c100c00c1c0cb332
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 302883217
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fc3e33cbcf2000f3323ccb0c100c00c10ccbf32
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
