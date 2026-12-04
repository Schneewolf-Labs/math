import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1419M : Machine 4 := unpackMachine4 751576677
noncomputable def c1419tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5deacd622c177a8f588b0001ccd622c177ac7538b05deacd4e2c000747538b0001c3d622c177a8f538b05dea001e2c00070f538b05dea000163000000001805dd20000600002000058c001c001e2c000733538b0
noncomputable def c1419tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x177ac7585c45deacd6171000747585c45dea3d6171177ac7535c4001c3d6171000733585c45deacd4d71177a8f535c4001ccd4d71177a80075c45deb1d622c000700075c4001c3d4d71000747535c4
noncomputable def c1419tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953859760) c1419tlll c1419tllr
noncomputable def c1419tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x177ab35862d5dea3d618b4007335862d5deb1d4d8b577ab35362d001d1d4d8b40070f5862d5dea3d4d8b577a800762d001c3d4d8b6abb8003d25000003b1c45cbb8003d250008001d8b4007335362d
noncomputable def c1419tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cbbea71d5572ee03c7556abb80f1d5572efac33555cbbea6cd55aaefa9b3556abbeb0cd5572ee03b35540006a717390001ac45ce40006b0c7395deb1d618b40006a6c739000003c5ce6abb80ecd55
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953859117) c1419tlrl c1419tlrr
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1419tll c1419tlr
noncomputable def c1419trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbd5788eb176f55ce3ac5d039788eb176f559e3ac5dbd57866b1740e59e3ac5d039738eb176f55cd9ac5dbd56766b1740e5cd9ac5dbd5601eb175cbbeb11d55aaefac475540e5807ac5d0396766b1740e5e19ac5d
noncomputable def c1419trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f55ce3abcebd5678eaf380e5ce3abcebd57866af3af55cd9abce0397866af380e59e3abcebd56766af3af55807abce0396766af3af558000b9ebd560000e080e58000b9e039601eaf380e5cd9abce
noncomputable def c1419trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1419trll c1419trlr
noncomputable def c1419trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f55e23a9e2bd5738ea7880e5e23a9e2bd5678ea78af55e19a9e2039678ea7880e5ce3a9e2bd57366a78af559d9a9e20397366a78af55807a9e2bd5788eaf380e5807a9e20396766a7880e5e19a9e2
noncomputable def c1419trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2abbeb11aebaaefa9c6badcbbeb11aebaaee03c6baeabbeb0caeb72ee03c6badcbbea71aebaaefa9b2baeabb80ecaeb72efa9b2baeabb8003aebaaee000120dcbb8003aeb72ee03b2badcbbeb0caeb
noncomputable def c1419trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974476997763) c1419trrl c1419trrr
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61708938190) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936661286229) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x311d4e3a3c75866a6cd1d9a00f51d619ac0f588ea6cd4c7a9eb11d4e203c75866a6c01d8001c0018000), (unpackWindows 8 3 5 0xaaeee5dd77a800ebd56072c0020000), c1419t⟩
theorem c1419tlll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlll.values = true := by
  decide +kernel
theorem c1419tllr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tllr.values = true := by
  decide +kernel
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953859760) c1419tlll c1419tllr (by decide +kernel) c1419tlll_closed c1419tllr_closed
theorem c1419tlrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrl.values = true := by
  decide +kernel
theorem c1419tlrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrr.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953859117) c1419tlrl c1419tlrr (by decide +kernel) c1419tlrl_closed c1419tlrr_closed
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trll.values = true := by
  decide +kernel
theorem c1419trlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trlr.values = true := by
  decide +kernel
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1419trll c1419trlr (by decide +kernel) c1419trll_closed c1419trlr_closed
theorem c1419trrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrl.values = true := by
  decide +kernel
theorem c1419trrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrr.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974476997763) c1419trrl c1419trrr (by decide +kernel) c1419trrl_closed c1419trrr_closed
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61708938190) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936661286229) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 815576677
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf01fc04301c3f3c01cc0403cc0f00f000c3030c3c00fc
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3303370cd30cb3c13f07cc1c304cc10f07fc1
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 879576677
noncomputable def c1421tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x700075c4001c7d4d7100071f588b0001d3d622c000763588b0001c7d4e2c00074f538b000000000600002000058c001c001e2c000763538b0
noncomputable def c1421tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x71f5362d001d3d4d8b5cbb8007d25bd6e001f494002000762d001d8d617100000003201001d8d4d7100071f585c4001d3d6171000000ec711
noncomputable def c1421tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1962227140) c1421tlll c1421tllr
noncomputable def c1421tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f5b9f53d5572ef3d4f5540006a717390001ac45ce5cbb9f53d550001a9b1ce40006b0c739001c7d618b40074f5862d001d8d618b400000f1739
noncomputable def c1421tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dea03eb175cbbe358d55bd6f8d635540e580fac5dbd6e7d63555cbbcf58d5572ef8d4f556f5be353d5572ee7d63556f5bcf58d55
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254460431701) c1421tlrl c1421tlrr
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983198765) c1421tll c1421tlr
noncomputable def c1421trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe58000b9e5dea0002e797748000382add20000e0804580003820397ac6b17577aeb1ac5d0397a9eb17577aea7ac5dadeba9eb176b7aeb1ac5d
noncomputable def c1421trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe580fa9e25dea03ea7880e5eb1abce5debac6af3ab7aeb1abce0397a9eaf3977aea7abce039603eaf3977a80fabceadea03eaf3ab7aea7abce
noncomputable def c1421trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987820845982) c1421trll c1421trlr
noncomputable def c1421trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f5b8007aeb72ee7d4ebadcbb8000483bd6e000120dcbb8007aeb0397ac6a78977aeb1a9e20397a9ea78977aea7a9e2adeba9ea78ab7aeb1a9e2
noncomputable def c1421trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6f8d62badcbbcf58aebbd6f3d62badcbbe358aebbd6f8d4ebadcbb9f58aeb72ef3d4ebaef5bcf53aeb72ef8d4ebaef5b9f58aeb
noncomputable def c1421trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254410099435) c1421trrl c1421trrr
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987821869538) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987821870173) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ac6b53d00fac6b13d60fac63539ea67d4c0038000), (unpackWindows 8 3 5 0xbd6ee5deb7aaef5001c072c0020000), c1421t⟩
theorem c1421tlll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlll.values = true := by
  decide +kernel
theorem c1421tllr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tllr.values = true := by
  decide +kernel
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1962227140) c1421tlll c1421tllr (by decide +kernel) c1421tlll_closed c1421tllr_closed
theorem c1421tlrl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlrl.values = true := by
  decide +kernel
theorem c1421tlrr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlrr.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254460431701) c1421tlrl c1421tlrr (by decide +kernel) c1421tlrl_closed c1421tlrr_closed
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983198765) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trll.values = true := by
  decide +kernel
theorem c1421trlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trlr.values = true := by
  decide +kernel
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987820845982) c1421trll c1421trlr (by decide +kernel) c1421trll_closed c1421trlr_closed
theorem c1421trrl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trrl.values = true := by
  decide +kernel
theorem c1421trrr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trrr.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254410099435) c1421trrl c1421trrr (by decide +kernel) c1421trrl_closed c1421trrr_closed
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987821869538) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987821870173) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 943576677
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0cc3c10334c3203f030100c00f000f00c1
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 1071576677
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3330c83c10334c3e0c04cfcf3f003c00c00f003f00c1
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 2784677
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc8c320cc8f3203040cd00c003c0cf03cd
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 69992677
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3040fcc3f00c1c3c003c00c303003c303c
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f30303370cd0f073c13f04c32
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 73192677
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3001030403c00c00f0c3c00fc
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033038303cc0f0cdcf04fc10334c32
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 76392677
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33070fc03070c100f303c00c00f0c3c00fc
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f303c337032cf04fc10334c32
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 79592677
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3f00c1c30403c00c00f0c3c00fc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0cc323f040cdc334c0e
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 105192677
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c3f3c01030403cc0f00f000c3030c3c00fc
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff0330f8303cc0c0cdc334fc10f073c1ff04c32
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 111592677
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1c3f00c1c30403cc0f00f000c3030c3c00fc
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0f0cd30cbfc1cf04fc10334c3e
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 130792677
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c8303030403000f00cd
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 197992677
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c0f00fc00c303000f30fc
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f30330c80f23f040cdc3370f2
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 201192677
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070fc00c003c03f3001
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033038303cc0c0f203370cd30cb0f2
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 204392677
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c103f30fc00c003cc0f00c1
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f30330c80f203370cdc0cb0f2
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 207592677
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1cf04fc1c3f00c100c003c03f30c1
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0f0f200c8c3203c8c0e
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 233192677
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c103070c133040fcc3f003c00c3030c0f3c01
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff0330f8303cc0cc3203c80cd3f07fc1c3370f2
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 239592677
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f070fc030703c00c003c03f30c1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0c0f2c3cb03203370cd30c8c3e
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 1538792677
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0cd00c003c0304c32
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 2818792677
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0c100c003c00040cd
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 4098792677
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0cd00c003c0304032
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 7938792677
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0cd00c003c0304c32
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 9218792677
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0c100c003c00040cd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 10498792677
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0cd00c003c0304032
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 14338792677
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c8303030c0c100c0c3000f00cd
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 15618792677
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c30703c00c303000f0c01
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c334c320c0cf03
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 16898792677
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c003c0304c32
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 22018792677
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c003c0304c32
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 386792677
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20c0cc323cc8cf203040cd00c003c0cf03cd
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 450792677
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20c0cf320f34c3233c8001030403c00c03300cf00cd
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 514792677
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc830330c8f3233c80cd0f3433c00c003c0304032
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 770792677
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccf0cd30cb333f3070c1330703c00c003c03040cd
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 2178792677
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc304cc1f30703c00c303000f00c1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf3330c8333cccff33
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 3458792677
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33c3370c1033700100c003c0304c32
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 4738792677
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c100c003cc0f30c1
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf3330c8333cccff33
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 8578792677
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c323cc8fcd33343cd30c8f3c0304c3c00c003c0cf00cd
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3c33333ccff233cbcf2ffc8ff3
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 9858792677
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03cc320ccccf30304c0d00c003c00040cd
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 16258792677
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333c334c320cccf33
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 22658792677
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc83cd3f34c3203040cd00c003c0cf0ccd
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcff33fc833333cfc3f
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 1029992677
noncomputable def c1459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c33c33f000f00f000c3030ccc30f0
noncomputable def c1459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3043fcccf00fcc3f33fc
noncomputable def c1459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1459tll c1459tlr
noncomputable def c1459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccb3cd30cb0cdcf04fc103343cd
noncomputable def c1459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccccce3fc8c0e3c38fce
noncomputable def c1459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1459trl c1459trr
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1459t⟩
theorem c1459tll_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tll.values = true := by
  decide +kernel
theorem c1459tlr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tlr.values = true := by
  decide +kernel
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1459tll c1459tlr (by decide +kernel) c1459tll_closed c1459tlr_closed
theorem c1459trl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459trl.values = true := by
  decide +kernel
theorem c1459trr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459trr.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1459trl c1459trr (by decide +kernel) c1459trl_closed c1459trr_closed
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 1033192677
noncomputable def c1460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0fc003c0cf30f000c033003c0cf0
noncomputable def c1460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f073010ff33fcc0040c1
noncomputable def c1460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1460tll c1460tlr
noncomputable def c1460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2cf34c323ccb0cdc03730d03343cd
noncomputable def c1460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccccfce3038f0e3338c33
noncomputable def c1460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1460trl c1460trr
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1460t⟩
theorem c1460tll_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tll.values = true := by
  decide +kernel
theorem c1460tlr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tlr.values = true := by
  decide +kernel
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1460tll c1460tlr (by decide +kernel) c1460tll_closed c1460tlr_closed
theorem c1460trl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460trl.values = true := by
  decide +kernel
theorem c1460trr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460trr.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1460trl c1460trr (by decide +kernel) c1460trl_closed c1460trr_closed
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 1036392677
noncomputable def c1461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcccf00fcc3f003cc0f30f000c00f033c033c
noncomputable def c1461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0cd0f373cdcf04fc1c304cc10f040cd
noncomputable def c1461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1461tll c1461tlr
noncomputable def c1461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecfc8ff2003b0f233c8f320ccb33203c83f2
noncomputable def c1461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c1461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1461trl c1461trr
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1461t⟩
theorem c1461tll_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tll.values = true := by
  decide +kernel
theorem c1461tlr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tlr.values = true := by
  decide +kernel
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1461tll c1461tlr (by decide +kernel) c1461tll_closed c1461tlr_closed
theorem c1461trl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461trl.values = true := by
  decide +kernel
theorem c1461trr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461trr.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1461trl c1461trr (by decide +kernel) c1461trl_closed c1461trr_closed
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 1039592677
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33403cd033f000c100f043ff0000f00cf0000c030f00cfc000fc
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcc0f33303ccccf30fc38c0330c0c8300e0cc380333
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 1065192677
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8001d49489a80077290000000c8053399d4d9d49ce6753675000029a320101127536751357000089c9d5c0002270002000048c000000006000001d4d180000875352308999d4d9d4
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x133a80ea6bb9cea03a9aec00000ea6934ce603aaada73980eaab6226a03a9aeeae88000382011203aaada75700075459cea001dca5357000754501120000e0889980eaab6
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321373562665) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a9a03a80038000), (unpackWindows 11 3 5 0x139d533a91359ce699cc899ceae4d5c02240020000), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321373562665) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 1090792677
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20cccc323cc8cf203040cd00c003c0cf03cd
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 1157992677
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c1c3f03fccff30c1
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203cb0f233c8c32c3343cdcf34f32
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccccce3c380cec338fce
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 1161192677
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc003c00c033003c033c
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3400dc03430d0f073c1cc040c1c304fc1
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1466tll c1466tlr
noncomputable def c1466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0f233c8ff230c8f32c3343cdcf340f2
noncomputable def c1466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf3333f38033033b0ce333b033
noncomputable def c1466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1466trl c1466trr
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466trl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trl.values = true := by
  decide +kernel
theorem c1466trr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trr.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1466trl c1466trr (by decide +kernel) c1466trl_closed c1466trr_closed
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 1164392677
noncomputable def c1467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c1467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320ccb3cd00cb03203370cd0f073c13f043cd
noncomputable def c1467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1467tll c1467tlr
noncomputable def c1467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0c38ff2003b00e33c83f23cc80f2c3cb3f2
noncomputable def c1467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfce0ccf33333383ce3c380cec33b3ce
noncomputable def c1467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1467trl c1467trr
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1467t⟩
theorem c1467tll_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tll.values = true := by
  decide +kernel
theorem c1467tlr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tlr.values = true := by
  decide +kernel
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1467tll c1467tlr (by decide +kernel) c1467tll_closed c1467tlr_closed
theorem c1467trl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467trl.values = true := by
  decide +kernel
theorem c1467trr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467trr.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1467trl c1467trr (by decide +kernel) c1467trl_closed c1467trr_closed
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 1167592677
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c80cf200f340fcd0c0c800c100f0400fc000c0003c033f000cd
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcc0f33303ccccf30fc38c0330ffc8300e0cc380333
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 24450832677
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c003c0304c32
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 24706832677
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203f43fd30c833c00c033000f00c1
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f3fc83c330fc0ff
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 24834832677
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320ff4c320cc80c100c003c0cf00fd
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f3fc83c330fc0ff
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 25090832677
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f33ff4c3203f403000f00c133f4c3f
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 1295648677
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c100ff303fc30ff0c3f0000f003f0000c30030c0fc3003c
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003f00fd0c0c830ce0ff073fc103f070fc133f0400fd
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 2575648677
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1c030703fc30ff3000130fc0003c000c003f0c0fc003fc
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c30320c33b30cecff0400fdc3f04cfc10ff0700fd
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 3855648677
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0304c0c1c0ff0c3fc00304003cc00f303f0000c003f030fc003fc
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003f00320c0c830cecff0400fdc3f04cfc10ff0700fd
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 7695648677
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce3003c0fc1003f43032000f003fc000c0303000fc000c1
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 8975648677
noncomputable def c1477tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89b0000cd00112d7b5f01304b5ed7c0011203b5f0000200ed4bc0008d7b52f130480ed7c0226cd7b72a089b00edca8826c03b72a000000ed79000000000600002000048c0000d7b5e4209b35edca8
noncomputable def c1477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x876bda948981daf6a52260001da940003daf2010008001da9609800076a50000000c80489835ed4e48260d7b539089800ed4e42260000139209800004e4826003b53900001daf201
noncomputable def c1477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2240630754512) c1477tll c1477tlr
noncomputable def c1477trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c1276e6164044bdb98594c1200661653048014b49011200661640449db98594c12f6aad253049daab490112f6aad260983daf6a50008f6bda948983daf6a5011276aad240448014b49
noncomputable def c1477trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2264d7b54fe09935ed53f226403b54fc8990000a1f8264000287e09900ed53f0112f6be4d80449daf9364c1276be4d8044800793601120000e0930480003824c12001e4d9304bdaf936
noncomputable def c1477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1306942740569) c1477trl c1477trr
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2239856572069) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed79daf6bda03b40038000), (unpackWindows 6 3 5 0x209811304c1202240020000), c1477t⟩
theorem c1477tll_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tll.values = true := by
  decide +kernel
theorem c1477tlr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tlr.values = true := by
  decide +kernel
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2240630754512) c1477tll c1477tlr (by decide +kernel) c1477tll_closed c1477tlr_closed
theorem c1477trl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trl.values = true := by
  decide +kernel
theorem c1477trr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trr.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1306942740569) c1477trl c1477trr (by decide +kernel) c1477trl_closed c1477trr_closed
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2239856572069) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 10255648677
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c00fd0c0c830ce00ff000c1000c003f0000f00fc1
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 15375648677
noncomputable def c1479tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89a35f3dac0000dcb5e40000772d790a6e803cf6b2978000048c0000000060297200001800008000123000000ed790
noncomputable def c1479tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d2e03b5f00002372d4bc0009dcb52f29ba7733dac2268dccf6b29ba3733dac2269dccf6b000200ed4bc
noncomputable def c1479tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2867484114348) c1479tlll c1479tllr
noncomputable def c1479tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d36d7f734374df72dcd00112d7f7340044f72dcd00112dcb734134db72dcd0dd36dcb734134df72dcd0
noncomputable def c1479tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8001da9534b8003811dd2e000e0440001daf2014d2e000080774b80002010000000c80400065af201
noncomputable def c1479tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3800431582416) c1479tlrl c1479tlrr
noncomputable def c1479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799839070144) c1479tll c1479tlr
noncomputable def c1479trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29ba1dafedd4d16fee66d7745bfb99b5226876bfb75345e5b99b5000996e5a940023fb96a5dd16001e6d7745e5b99b5
noncomputable def c1479trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x112001e8d80448000382bc120000e093459daf9f5a6e996e5bb489a3fb96eda6e8fee5bb77459daf9f5
noncomputable def c1479trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591201539821) c1479trll c1479trlr
noncomputable def c1479trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdd36fee693b74de5b9a4e4d36fee693b74d9dafa4e0112fee68db74d8007a4e4d3676be93934de5b9a4e
noncomputable def c1479trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6e8d7f579e9ba772d5e72268d7f579e9ba372d5e7a6e80002e7e9ba00ed5bf2268dcb579c89a772d5e7
noncomputable def c1479trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591094877087) c1479trrl c1479trrr
noncomputable def c1479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18494495286) c1479trl c1479trr
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2849710831269) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35fd7f7396e4ed7f72d6e5a03b40038000), (unpackWindows 10 3 5 0x374da69bdd2e9a5e9ba1134a5e002240020000), c1479t⟩
theorem c1479tlll_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlll.values = true := by
  decide +kernel
theorem c1479tllr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tllr.values = true := by
  decide +kernel
theorem c1479tll_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2867484114348) c1479tlll c1479tllr (by decide +kernel) c1479tlll_closed c1479tllr_closed
theorem c1479tlrl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlrl.values = true := by
  decide +kernel
theorem c1479tlrr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlrr.values = true := by
  decide +kernel
theorem c1479tlr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3800431582416) c1479tlrl c1479tlrr (by decide +kernel) c1479tlrl_closed c1479tlrr_closed
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799839070144) c1479tll c1479tlr (by decide +kernel) c1479tll_closed c1479tlr_closed
theorem c1479trll_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trll.values = true := by
  decide +kernel
theorem c1479trlr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trlr.values = true := by
  decide +kernel
theorem c1479trl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591201539821) c1479trll c1479trlr (by decide +kernel) c1479trll_closed c1479trlr_closed
theorem c1479trrl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trrl.values = true := by
  decide +kernel
theorem c1479trrr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trrr.values = true := by
  decide +kernel
theorem c1479trr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591094877087) c1479trrl c1479trrr (by decide +kernel) c1479trrl_closed c1479trrr_closed
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18494495286) c1479trl c1479trr (by decide +kernel) c1479trl_closed c1479trr_closed
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2849710831269) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 16655648677
noncomputable def c1480tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1137adeb0004480f7ac04c1603deb0170580f7ac000017ab5e4000200ed4bc00000000600002000048c000003b5e400025ead4bc
noncomputable def c1480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22615bd6eb400256f56a522607bd6eb60b81ef5bad000156bc80400200076a55c177adeb000000003201000076bc8040021ef56a5
noncomputable def c1480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307245771456) c1480tll c1480tlr
noncomputable def c1480trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c16001e1780449ef583601135bd60d9305800785e4c260000e0970980003822260001ef360b80007bcd01120000e080448007836
noncomputable def c1480trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b85eb75d7226003dd75e0b800f75d722617add75c898000099f5c167bd6179305d6f585e5c175bd617a0b8000099f
noncomputable def c1480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307178915934) c1480trl c1480trr
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248506563501) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6e03deb7a9ef5bd5a03b40038000), (unpackWindows 7 3 5 0x105c08982e0b4c1602240020000), c1480t⟩
theorem c1480tll_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tll.values = true := by
  decide +kernel
theorem c1480tlr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tlr.values = true := by
  decide +kernel
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307245771456) c1480tll c1480tlr (by decide +kernel) c1480tll_closed c1480tlr_closed
theorem c1480trl_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480trl.values = true := by
  decide +kernel
theorem c1480trr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480trr.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307178915934) c1480trl c1480trr (by decide +kernel) c1480trl_closed c1480trr_closed
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248506563501) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 20495648677
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04003c00ff00ffc0cfc00ff0000c030f000fc03ff0
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce00ff40ffd0c0c83fce
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 21775648677
noncomputable def c1482tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11203b5f4134b80ed7d022680002f3000200ed4bc0008d7b52f297a0000bcc2268d7b6eb089a00edbaca5e803b6eb000000ed79000000000600002000048c0000d7b5e4297a35edbac
noncomputable def c1482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f4b9daba410112f6ae9040449daba41000876bda940023daf6a54d2e76ae9040001daf2010000f6bc806f4bb5ed7d00112d7b5f4134bb5ed7d00000000c80400200076a5
noncomputable def c1482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3250083256272) c1482tll c1482tlr
noncomputable def c1482trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbd2e0000e08044800783601120000e0889a3daf6dda5e8f6bdb7534b8000382226876bdb7489a00076dda5e8001db7534b8013a41bd2ef6ae9040448013a41bd2e004e90697a1daf6dd
noncomputable def c1482trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89835ed5bfa5e0d7b56fc89800ed5bf2260000267e978000099fa5e003b56fc044bdaf8364d2ef6be0d934b9daf836bd2e001e0d80449daf836bd2e76be0daf4bbdaf836
noncomputable def c1482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325936965686) c1482trl c1482trr
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326001601089) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed79daf6bda03b40038000), (unpackWindows 7 3 5 0x17a5d34bd2f4226802240020000), c1482t⟩
theorem c1482tll_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tll.values = true := by
  decide +kernel
theorem c1482tlr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tlr.values = true := by
  decide +kernel
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3250083256272) c1482tll c1482tlr (by decide +kernel) c1482tll_closed c1482tlr_closed
theorem c1482trl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trl.values = true := by
  decide +kernel
theorem c1482trr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trr.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325936965686) c1482trl c1482trr (by decide +kernel) c1482trl_closed c1482trr_closed
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326001601089) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 23055648677
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd03ff400c103f0400fd000f003fc000c003f003fc00ffc
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce0c3c833f20ffc83fce
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 2607648677
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000400c100ff303fcf0ff3c3f0000f003f0000c30030c0fc3003c
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fe3c03f00fd0c0c830fef3f04ffc1f03040fc1c3f0400fd
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 3887648677
noncomputable def c1485tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x200ef4c4226603be3c08d9e779da82366f8e76a26a9e779da800099de5ad153e0000a9c0008f8e5a9000000ef89000000000600002000048c4cf80002a726a9be39da8
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x46ef3bccd4cf8001df555356f3bccd6cd51cef334046c73bccd6cd5bcef3355351df1ccd6cd477c733400200077a50000000c8040001df1201011277c7335535473bccd
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840906992) c1485tll c1485tlr
noncomputable def c1485trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x469df19e654d51cee7995351df19e654d4001e6f9b3500079be6cd477c679933b000038254ec0000e0804480003822266001f9666a98007e599f2a0000e0804480079be
noncomputable def c1485trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aa79de55bc8d9e77956f236603bd51e6a9be3956f2366f8e55bc8998000b1f9aa60002c7db356f3b9e6011b1cee7995356f3b9e6011bbcee79a6a980ef547
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1869727644134) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1459752040405) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xde771cef3bcbe393be203bc0038000), (unpackWindows 11 3 5 0xa9f133e11b39aa644cc046b66a54d402240020000), c1485t⟩
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tll.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlr.values = true := by
  decide +kernel
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840906992) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trl.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trr.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1869727644134) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1459752040405) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 7727648677
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe3c03c3032003f430fd3c0c803fc00304003c000c003f00c0f00fc1
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 14127648677
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cff0f3fcfcff0003c000c3f03000fc003fc
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3c3fbf0fe3c0fc3032003f4f0fdfc3f430fe
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 15407648677
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x76bc80775b80002010000000c80735db5fdcd4dd6e03b5f00044b5fdcd44d6e000080400200ed4bc4e6a03cf6b379a80f3dacade000012300000000180adc80000600002000048c000003b5e4135b80ed7c0
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xde6a03b56febba8000b9f4e6a03b56febbc9dafaf6cd76001eb3889c9dafaf6226a0002e7ef048000382aeea76bfb740448000382cd56001e6d775b80038110008001da96b7800076a5226a76bfb740448007ab6
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330231916561) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5e03b40038000), (unpackWindows 13 3 5 0x66bbaef244e775ba6b7aeebbcd539a9135ade002240020000), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330231916561) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 16687648677
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc13cff3f3fc0030403fc000c003f0000f033fc
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3c3fbf0fe3c0fff0323c3f7f0fd0c0c830fe
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 21807648677
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe3c0fc00fd0c3f4303200ff000c1000c003f0000f00fc1
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 23087648677
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fc00fd0c0c830fe00ff000c1000c003f0000f00fc1
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 79656677
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b003c3f4fc103f4c320f040c1c3040fc00c003cc3f33c1
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 143656677
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330c8c0e03f73c13f070fdc30400103040fc00c003cc3f03c1
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 207656677
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330c8c0ec3f4fc103f40320f040c1c3040fc00c003cc3f33c1
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 271656677
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033038003c3f4fc103f4c320f040c1c3040fc00c003cc3f33c1
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 399656677
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd30c8c0e03f00c100c0c3000f03c1
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 463656677
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0c01030703c00c303000f00fc
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380fd0f073c13f070fd
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 527656677
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303f4c3230380c100c003c03f03c1
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
