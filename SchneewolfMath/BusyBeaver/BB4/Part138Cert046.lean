import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4948M : Machine 4 := unpackMachine4 6184643497
noncomputable def c4948tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13ff3ffc03043fc00c00f0c3c33fc
noncomputable def c4948tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8fc1f3043c1cf07fc1
noncomputable def c4948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c4948tll c4948tlr
noncomputable def c4948trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccff3ffcc033ccf8f3efcf8cf3
noncomputable def c4948trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c4948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c4948trl c4948trr
noncomputable def c4948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4948tl c4948tr
noncomputable def c4948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4948t⟩
theorem c4948tll_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948tll.values = true := by
  decide +kernel
theorem c4948tlr_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948tlr.values = true := by
  decide +kernel
theorem c4948tl_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c4948tll c4948tlr (by decide +kernel) c4948tll_closed c4948tlr_closed
theorem c4948trl_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948trl.values = true := by
  decide +kernel
theorem c4948trr_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948trr.values = true := by
  decide +kernel
theorem c4948tr_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c4948trl c4948trr (by decide +kernel) c4948trl_closed c4948trr_closed
theorem c4948t_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4948tl c4948tr (by decide +kernel) c4948tl_closed c4948tr_closed
noncomputable def c4948 : VerifiedNonhalting4 := ⟨c4948M,
  GhostNGram.check_neverHalts c4948M c4948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4948t_closed)⟩
noncomputable def c4949M : Machine 4 := unpackMachine4 6187843497
noncomputable def c4949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f23cfc8f3c1fcf04033200ff000c1000c0c0f0f03c033c1
noncomputable def c4949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33cc00ff003c30cfffcfb003303cf83f3e3fcf830f3
noncomputable def c4949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c4949tl c4949tr
noncomputable def c4949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c4949t⟩
theorem c4949tl_closed : every (GhostNGram.checkLocal c4949M c4949S 2) c4949tl.values = true := by
  decide +kernel
theorem c4949tr_closed : every (GhostNGram.checkLocal c4949M c4949S 2) c4949tr.values = true := by
  decide +kernel
theorem c4949t_closed : every (GhostNGram.checkLocal c4949M c4949S 2) c4949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c4949tl c4949tr (by decide +kernel) c4949tl_closed c4949tr_closed
noncomputable def c4949 : VerifiedNonhalting4 := ⟨c4949M,
  GhostNGram.check_neverHalts c4949M c4949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4949t_closed)⟩
noncomputable def c4950M : Machine 4 := unpackMachine4 6191043497
noncomputable def c4950tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13ff3ffc03043fc00c00f0c3c33fc
noncomputable def c4950tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8f32fcc8332cf04fc1ff07332
noncomputable def c4950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4950tll c4950tlr
noncomputable def c4950trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff3ffcccf33cfbf3e00cfcf3
noncomputable def c4950trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c4950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c4950trl c4950trr
noncomputable def c4950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c4950tl c4950tr
noncomputable def c4950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4950t⟩
theorem c4950tll_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950tll.values = true := by
  decide +kernel
theorem c4950tlr_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950tlr.values = true := by
  decide +kernel
theorem c4950tl_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4950tll c4950tlr (by decide +kernel) c4950tll_closed c4950tlr_closed
theorem c4950trl_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950trl.values = true := by
  decide +kernel
theorem c4950trr_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950trr.values = true := by
  decide +kernel
theorem c4950tr_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c4950trl c4950trr (by decide +kernel) c4950trl_closed c4950trr_closed
theorem c4950t_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c4950tl c4950tr (by decide +kernel) c4950tl_closed c4950tr_closed
noncomputable def c4950 : VerifiedNonhalting4 := ⟨c4950M,
  GhostNGram.check_neverHalts c4950M c4950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4950t_closed)⟩
noncomputable def c4951M : Machine 4 := unpackMachine4 6197443497
noncomputable def c4951tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8c68a00009bd00468a026ef8ec0468a00009bd08c68a026efbc8a2a8a00009bd05468a00009bd00023400009ba80468a026efbc8000000006f89c0000000000180000004df0d18000000c346f89c5468a026efbc8
noncomputable def c4951tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xa2a31bbeef8ec04631bbeef8ec8d151bbeef8ec8c631026ef8ec00011bbeef8ec00231bbeef8eca2a31026ef8ec04631026ef8ec8d151026ef8ec8c68a026ef8ec00011026ef8ec00231026ef8ec54631026ef8ec
noncomputable def c4951tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484933443811564) c4951tlll c4951tllr
noncomputable def c4951tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x46344ddf7c29546344ddf7c29002344ddf7c295463400137c298c63400137c29a2a344ddf7c290023400137c29a2a3400137c2900000be1a32018c631bbeef8ec00000000032018d15400137c290463400137c29
noncomputable def c4951tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xa2a31026f8dd204631026f8dd200011026f8dd28d151026f8dd200231026f8dd20468a026f8dd25468a026f8dd200000c34643820001100137c51000000006438200000026f86c68c68a026f8dd2
noncomputable def c4951tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469727760776233) c4951tlrl c4951tlrr
noncomputable def c4951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484554303895788) c4951tll c4951tlr
noncomputable def c4951trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2340000050f002344df0d50f55154000004838c631bbef8dd20468a000004838d15400000483a2a31bbef8dd204631bbef8dd28d151bbef8dd28c631026f8dd200011bbef8dd200231bbef8dd254631bbef8dd2
noncomputable def c4951trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xa2a3100137a3f0463100137a3f8c68a00137a3f8d15100137a3f0023100137a3f0468a026f89370001100003a3f5468a00000a2700007be1a3793a2a8a00000a278c68a00000a2700011be1a3a3f
noncomputable def c4951trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30064785299) c4951trll c4951trlr
noncomputable def c4951trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x4634026ef55f54634026ef55f546340000955fa2a340000955f046340000955f8c6340000955f546314ddf7a3f8c6314ddf7a3fa2a314ddf7a3f8c63100137a3f002314ddf7a3f046314ddf7a3f8d1540000955f
noncomputable def c4951trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x5463b4ddf77e38c63b4ddf77e30023b4ddf77e3a2a3b4ddf77e30463b4ddf77e30463b001377e35463b001377e30023b001377e38d152001377e38d15b001377e3a2a3b001377e38c63b001377e3
noncomputable def c4951trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469726495110495) c4951trrl c4951trrr
noncomputable def c4951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484551152171583) c4951trl c4951trr
noncomputable def c4951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484551191760338) c4951tl c4951tr
noncomputable def c4951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x26f84ddf700137026ef4df0d00009be1a30000300000), (unpackWindows 18 4 5 0x8c6345463404634a2a34002348d1548c6315463104631a2a31002318d151000118c68a5468a0468aa2a8a00000), c4951t⟩
theorem c4951tlll_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951tlll.values = true := by
  decide +kernel
theorem c4951tllr_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951tllr.values = true := by
  decide +kernel
theorem c4951tll_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484933443811564) c4951tlll c4951tllr (by decide +kernel) c4951tlll_closed c4951tllr_closed
theorem c4951tlrl_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951tlrl.values = true := by
  decide +kernel
theorem c4951tlrr_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951tlrr.values = true := by
  decide +kernel
theorem c4951tlr_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469727760776233) c4951tlrl c4951tlrr (by decide +kernel) c4951tlrl_closed c4951tlrr_closed
theorem c4951tl_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484554303895788) c4951tll c4951tlr (by decide +kernel) c4951tll_closed c4951tlr_closed
theorem c4951trll_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951trll.values = true := by
  decide +kernel
theorem c4951trlr_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951trlr.values = true := by
  decide +kernel
theorem c4951trl_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30064785299) c4951trll c4951trlr (by decide +kernel) c4951trll_closed c4951trlr_closed
theorem c4951trrl_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951trrl.values = true := by
  decide +kernel
theorem c4951trrr_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951trrr.values = true := by
  decide +kernel
theorem c4951trr_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469726495110495) c4951trrl c4951trrr (by decide +kernel) c4951trrl_closed c4951trrr_closed
theorem c4951tr_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484551152171583) c4951trl c4951trr (by decide +kernel) c4951trl_closed c4951trr_closed
theorem c4951t_closed : every (GhostNGram.checkLocal c4951M c4951S 3) c4951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484551191760338) c4951tl c4951tr (by decide +kernel) c4951tl_closed c4951tr_closed
noncomputable def c4951 : VerifiedNonhalting4 := ⟨c4951M,
  GhostNGram.check_neverHalts c4951M c4951S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4951t_closed)⟩
noncomputable def c4952M : Machine 4 := unpackMachine4 6200643497
noncomputable def c4952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320330433c10ff0403fc000c0c0f033fc000c1
noncomputable def c4952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03f3c00cc30f30f3cf0ff3
noncomputable def c4952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c4952tl c4952tr
noncomputable def c4952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c4952t⟩
theorem c4952tl_closed : every (GhostNGram.checkLocal c4952M c4952S 2) c4952tl.values = true := by
  decide +kernel
theorem c4952tr_closed : every (GhostNGram.checkLocal c4952M c4952S 2) c4952tr.values = true := by
  decide +kernel
theorem c4952t_closed : every (GhostNGram.checkLocal c4952M c4952S 2) c4952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c4952tl c4952tr (by decide +kernel) c4952tl_closed c4952tr_closed
noncomputable def c4952 : VerifiedNonhalting4 := ⟨c4952M,
  GhostNGram.check_neverHalts c4952M c4952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4952t_closed)⟩
noncomputable def c4953M : Machine 4 := unpackMachine4 6207043497
noncomputable def c4953tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xa468a026ef8ec5468a026ef8ec8c68a026ef8eca468a00009bd05468a00009bd08c68a00009bd00468a026ef8eca2a8a00009bd00023400009ba88d154026efbc8000000006f89c000000000018000000be1a9180000006a46f89c0468a00009bd0
noncomputable def c4953tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x4634bbeef8ec00234bbeef8eca2a34bbeef8ec8c691026ef8ec04691026ef8ec54691026ef8eca4691026ef8eca4631026ef8ec54631026ef8ec8c631026ef8eca2a31026ef8ec8d151026ef8ec00231026ef8ec04631026ef8ec8d231026ef8ec
noncomputable def c4953tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73055271148) c4953tlll c4953tllr
noncomputable def c4953tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x468a4ddf7c518d23400137c290001100137c518c63400137c290463400137c295463400137c29a463400137c290023400137c2900000c35232018d15400137c298d234bbeef8ec8c634bbeef8eca4634bbeef8ec0000000003201a2a3400137c29
noncomputable def c4953tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x468a026f8dd25468a026f8dd28d234bbef8daa8c634bbef8daaa4634bbef8daa00000026f86c604634bbef8daa00234bbef8daaa2a34bbef8daa00000000643828c68a4ddf7c51a468a4ddf7c51000006a46438254634bbef8daa
noncomputable def c4953tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484934709476433) c4953tlrl c4953tlrr
noncomputable def c4953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484567188797676) c4953tll c4953tlr
noncomputable def c4953trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x468a000004838c691026f8dd2a4691026f8dd204691026f8dd2a4631026f8dd28d231026f8dd254691026f8dd254631026f8dd2a2a31026f8dd204631026f8dd28d151026f8dd2a468a026f8dd200011026f8dd200231026f8dd28c631026f8dd2
noncomputable def c4953trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x8d15100137a3f00011c3523a3fa468a00137a3f8d154026f89378c68a00000a270468a4df0da270001100003a3fa2a8a00000a27000070000379300007c3523793002340000050f8d15400000483000004df0d48300234be1a950f5468a00000a27
noncomputable def c4953trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1496796102657155) c4953trll c4953trlr
noncomputable def c4953trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x8c6340000955f046340000955f546340000955f8d1540000955f8c6914ddf7a3fa46914ddf7a3fa2a340000955f046914ddf7a3fa463100137a3f8d23100137a3f5463100137a3fa2a3100137a3f0463100137a3f8c63100137a3f546914ddf7a3f
noncomputable def c4953trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x8c69b4ddf77e3a469b4ddf77e30469b4ddf77e3a463b001377e38d23b001377e35469b4ddf77e35463b001377e3a2a3b001377e30463b001377e38d15b001377e38d234026ef55fa2a92001377e30023b001377e38c63b001377e3
noncomputable def c4953trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2891938919388511) c4953trrl c4953trrr
noncomputable def c4953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2409477929535) c4953trl c4953trr
noncomputable def c4953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2470095862336978) c4953tl c4953tr
noncomputable def c4953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x26f84ddf700137026ef4df0dbe1a900009c35230000300000), (unpackWindows 27 4 5 0x8d234a46348c6345463404634a2a34002348d154a46918c69154691046918d231a46318c6315463104631a2a31002318d15100011a468a8c68a5468a0468aa2a8a00000), c4953t⟩
theorem c4953tlll_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953tlll.values = true := by
  decide +kernel
theorem c4953tllr_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953tllr.values = true := by
  decide +kernel
theorem c4953tll_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73055271148) c4953tlll c4953tllr (by decide +kernel) c4953tlll_closed c4953tllr_closed
theorem c4953tlrl_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953tlrl.values = true := by
  decide +kernel
theorem c4953tlrr_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953tlrr.values = true := by
  decide +kernel
theorem c4953tlr_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484934709476433) c4953tlrl c4953tlrr (by decide +kernel) c4953tlrl_closed c4953tlrr_closed
theorem c4953tl_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484567188797676) c4953tll c4953tlr (by decide +kernel) c4953tll_closed c4953tlr_closed
theorem c4953trll_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953trll.values = true := by
  decide +kernel
theorem c4953trlr_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953trlr.values = true := by
  decide +kernel
theorem c4953trl_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1496796102657155) c4953trll c4953trlr (by decide +kernel) c4953trll_closed c4953trlr_closed
theorem c4953trrl_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953trrl.values = true := by
  decide +kernel
theorem c4953trrr_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953trrr.values = true := by
  decide +kernel
theorem c4953trr_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2891938919388511) c4953trrl c4953trrr (by decide +kernel) c4953trrl_closed c4953trrr_closed
theorem c4953tr_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2409477929535) c4953trl c4953trr (by decide +kernel) c4953trl_closed c4953trr_closed
theorem c4953t_closed : every (GhostNGram.checkLocal c4953M c4953S 3) c4953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2470095862336978) c4953tl c4953tr (by decide +kernel) c4953tl_closed c4953tr_closed
noncomputable def c4953 : VerifiedNonhalting4 := ⟨c4953M,
  GhostNGram.check_neverHalts c4953M c4953S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4953t_closed)⟩
noncomputable def c4954M : Machine 4 := unpackMachine4 15106291497
noncomputable def c4954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc0cf0f3c00c3c30f0f3f3c
noncomputable def c4954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccff0ccbc330304ccdf334cf3
noncomputable def c4954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4954tl c4954tr
noncomputable def c4954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4954t⟩
theorem c4954tl_closed : every (GhostNGram.checkLocal c4954M c4954S 1) c4954tl.values = true := by
  decide +kernel
theorem c4954tr_closed : every (GhostNGram.checkLocal c4954M c4954S 1) c4954tr.values = true := by
  decide +kernel
theorem c4954t_closed : every (GhostNGram.checkLocal c4954M c4954S 1) c4954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4954tl c4954tr (by decide +kernel) c4954tl_closed c4954tr_closed
noncomputable def c4954 : VerifiedNonhalting4 := ⟨c4954M,
  GhostNGram.check_neverHalts c4954M c4954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4954t_closed)⟩
noncomputable def c4955M : Machine 4 := unpackMachine4 15106299497
noncomputable def c4955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfcf3c3ff000c3c30fcc3c3c
noncomputable def c4955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d030400d3ff3ffc0004c0d
noncomputable def c4955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c4955tll c4955tlr
noncomputable def c4955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3300c8332f334fcdff34c33
noncomputable def c4955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c4955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c4955trl c4955trr
noncomputable def c4955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4955tl c4955tr
noncomputable def c4955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4955t⟩
theorem c4955tll_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955tll.values = true := by
  decide +kernel
theorem c4955tlr_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955tlr.values = true := by
  decide +kernel
theorem c4955tl_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c4955tll c4955tlr (by decide +kernel) c4955tll_closed c4955tlr_closed
theorem c4955trl_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955trl.values = true := by
  decide +kernel
theorem c4955trr_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955trr.values = true := by
  decide +kernel
theorem c4955tr_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c4955trl c4955trr (by decide +kernel) c4955trl_closed c4955trr_closed
theorem c4955t_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4955tl c4955tr (by decide +kernel) c4955tl_closed c4955tr_closed
noncomputable def c4955 : VerifiedNonhalting4 := ⟨c4955M,
  GhostNGram.check_neverHalts c4955M c4955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4955t_closed)⟩
noncomputable def c4956M : Machine 4 := unpackMachine4 15106315497
noncomputable def c4956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c4956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03043c13334ffc33f3cfc0ff3ffc
noncomputable def c4956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4956tll c4956tlr
noncomputable def c4956trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc333f37fcd0cc8333
noncomputable def c4956trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c4956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c4956trl c4956trr
noncomputable def c4956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4956tl c4956tr
noncomputable def c4956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4956t⟩
theorem c4956tll_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956tll.values = true := by
  decide +kernel
theorem c4956tlr_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956tlr.values = true := by
  decide +kernel
theorem c4956tl_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4956tll c4956tlr (by decide +kernel) c4956tll_closed c4956tlr_closed
theorem c4956trl_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956trl.values = true := by
  decide +kernel
theorem c4956trr_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956trr.values = true := by
  decide +kernel
theorem c4956tr_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c4956trl c4956trr (by decide +kernel) c4956trl_closed c4956trr_closed
theorem c4956t_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4956tl c4956tr (by decide +kernel) c4956tl_closed c4956tr_closed
noncomputable def c4956 : VerifiedNonhalting4 := ⟨c4956M,
  GhostNGram.check_neverHalts c4956M c4956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4956t_closed)⟩
noncomputable def c4957M : Machine 4 := unpackMachine4 15106371497
noncomputable def c4957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c4957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3333f7cfd0cc8cf3
noncomputable def c4957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4957tl c4957tr
noncomputable def c4957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4957t⟩
theorem c4957tl_closed : every (GhostNGram.checkLocal c4957M c4957S 1) c4957tl.values = true := by
  decide +kernel
theorem c4957tr_closed : every (GhostNGram.checkLocal c4957M c4957S 1) c4957tr.values = true := by
  decide +kernel
theorem c4957t_closed : every (GhostNGram.checkLocal c4957M c4957S 1) c4957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4957tl c4957tr (by decide +kernel) c4957tl_closed c4957tr_closed
noncomputable def c4957 : VerifiedNonhalting4 := ⟨c4957M,
  GhostNGram.check_neverHalts c4957M c4957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4957t_closed)⟩
noncomputable def c4958M : Machine 4 := unpackMachine4 15106379497
noncomputable def c4958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03043c133f3cfc00c3c30f0f03fc
noncomputable def c4958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff0cccf33ff7ffd0cc8ff3
noncomputable def c4958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4958tl c4958tr
noncomputable def c4958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4958t⟩
theorem c4958tl_closed : every (GhostNGram.checkLocal c4958M c4958S 1) c4958tl.values = true := by
  decide +kernel
theorem c4958tr_closed : every (GhostNGram.checkLocal c4958M c4958S 1) c4958tr.values = true := by
  decide +kernel
theorem c4958t_closed : every (GhostNGram.checkLocal c4958M c4958S 1) c4958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4958tl c4958tr (by decide +kernel) c4958tl_closed c4958tr_closed
noncomputable def c4958 : VerifiedNonhalting4 := ⟨c4958M,
  GhostNGram.check_neverHalts c4958M c4958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4958t_closed)⟩
noncomputable def c4959M : Machine 4 := unpackMachine4 15106395497
noncomputable def c4959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43fc0304cfc00c3c30f0f3cfc
noncomputable def c4959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3f0ccbc3333cccff
noncomputable def c4959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4959tl c4959tr
noncomputable def c4959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4959t⟩
theorem c4959tl_closed : every (GhostNGram.checkLocal c4959M c4959S 1) c4959tl.values = true := by
  decide +kernel
theorem c4959tr_closed : every (GhostNGram.checkLocal c4959M c4959S 1) c4959tr.values = true := by
  decide +kernel
theorem c4959t_closed : every (GhostNGram.checkLocal c4959M c4959S 1) c4959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4959tl c4959tr (by decide +kernel) c4959tl_closed c4959tr_closed
noncomputable def c4959 : VerifiedNonhalting4 := ⟨c4959M,
  GhostNGram.check_neverHalts c4959M c4959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4959t_closed)⟩
noncomputable def c4960M : Machine 4 := unpackMachine4 16386275497
noncomputable def c4960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34c0d03070c1f0373fc3ff3cf000c0cf00ff3ffc
noncomputable def c4960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3cc0ffc3fff32c0cf332ff343323cc8cf3
noncomputable def c4960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4960tl c4960tr
noncomputable def c4960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4960t⟩
theorem c4960tl_closed : every (GhostNGram.checkLocal c4960M c4960S 1) c4960tl.values = true := by
  decide +kernel
theorem c4960tr_closed : every (GhostNGram.checkLocal c4960M c4960S 1) c4960tr.values = true := by
  decide +kernel
theorem c4960t_closed : every (GhostNGram.checkLocal c4960M c4960S 1) c4960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4960tl c4960tr (by decide +kernel) c4960tl_closed c4960tr_closed
noncomputable def c4960 : VerifiedNonhalting4 := ⟨c4960M,
  GhostNGram.check_neverHalts c4960M c4960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4960t_closed)⟩
noncomputable def c4961M : Machine 4 := unpackMachine4 16386379497
noncomputable def c4961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3fcccff0cc8ffdfff4cf3f3f7c3d33f40c100c03fc0f043fd
noncomputable def c4961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4961t⟩
theorem c4961t_closed : every (GhostNGram.checkLocal c4961M c4961S 1) c4961t.values = true := by
  decide +kernel
noncomputable def c4961 : VerifiedNonhalting4 := ⟨c4961M,
  GhostNGram.check_neverHalts c4961M c4961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4961t_closed)⟩
noncomputable def c4962M : Machine 4 := unpackMachine4 16386395497
noncomputable def c4962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0cc8cf303040300ff3c3d
noncomputable def c4962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4962t⟩
theorem c4962t_closed : every (GhostNGram.checkLocal c4962M c4962S 1) c4962t.values = true := by
  decide +kernel
noncomputable def c4962 : VerifiedNonhalting4 := ⟨c4962M,
  GhostNGram.check_neverHalts c4962M c4962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4962t_closed)⟩
noncomputable def c4963M : Machine 4 := unpackMachine4 17672643497
noncomputable def c4963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff0cc332f038cf330cb0010307cfc00c0cfc0ff3c32
noncomputable def c4963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4963t⟩
theorem c4963t_closed : every (GhostNGram.checkLocal c4963M c4963S 1) c4963t.values = true := by
  decide +kernel
noncomputable def c4963 : VerifiedNonhalting4 := ⟨c4963M,
  GhostNGram.check_neverHalts c4963M c4963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4963t_closed)⟩
noncomputable def c4964M : Machine 4 := unpackMachine4 17704643497
noncomputable def c4964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3e33cc0c100c03fcf004332
noncomputable def c4964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4964t⟩
theorem c4964t_closed : every (GhostNGram.checkLocal c4964M c4964S 1) c4964t.values = true := by
  decide +kernel
noncomputable def c4964 : VerifiedNonhalting4 := ⟨c4964M,
  GhostNGram.check_neverHalts c4964M c4964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4964t_closed)⟩
noncomputable def c4965M : Machine 4 := unpackMachine4 2325443577
noncomputable def c4965tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c0cf003cc0f0c3cccc30f000c30300cc33f0
noncomputable def c4965tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff04cc1f304fc10ff33fc3cf3f3cc3f00c1
noncomputable def c4965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c4965tll c4965tlr
noncomputable def c4965trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce333830e3c3bf0e0fc8ff203c8cf2f3cbff2
noncomputable def c4965trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f33ccff3303ff0f
noncomputable def c4965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4965trl c4965trr
noncomputable def c4965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4965tl c4965tr
noncomputable def c4965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4965t⟩
theorem c4965tll_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965tll.values = true := by
  decide +kernel
theorem c4965tlr_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965tlr.values = true := by
  decide +kernel
theorem c4965tl_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c4965tll c4965tlr (by decide +kernel) c4965tll_closed c4965tlr_closed
theorem c4965trl_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965trl.values = true := by
  decide +kernel
theorem c4965trr_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965trr.values = true := by
  decide +kernel
theorem c4965tr_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4965trl c4965trr (by decide +kernel) c4965trl_closed c4965trr_closed
theorem c4965t_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4965tl c4965tr (by decide +kernel) c4965tl_closed c4965tr_closed
noncomputable def c4965 : VerifiedNonhalting4 := ⟨c4965M,
  GhostNGram.check_neverHalts c4965M c4965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4965t_closed)⟩
noncomputable def c4966M : Machine 4 := unpackMachine4 2335043577
noncomputable def c4966tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc3c33f0c0f333000c30300cc00f0
noncomputable def c4966tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f04fc1ff04cc10ff33fc0307cc1
noncomputable def c4966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c4966tll c4966tlr
noncomputable def c4966trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c3bf0e00cfff2f3c83f23fc830e
noncomputable def c4966trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f003cc0ff03cccf
noncomputable def c4966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c4966trl c4966trr
noncomputable def c4966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4966tl c4966tr
noncomputable def c4966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4966t⟩
theorem c4966tll_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966tll.values = true := by
  decide +kernel
theorem c4966tlr_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966tlr.values = true := by
  decide +kernel
theorem c4966tl_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c4966tll c4966tlr (by decide +kernel) c4966tll_closed c4966tlr_closed
theorem c4966trl_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966trl.values = true := by
  decide +kernel
theorem c4966trr_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966trr.values = true := by
  decide +kernel
theorem c4966tr_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c4966trl c4966trr (by decide +kernel) c4966trl_closed c4966trr_closed
theorem c4966t_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4966tl c4966tr (by decide +kernel) c4966tl_closed c4966tr_closed
noncomputable def c4966 : VerifiedNonhalting4 := ⟨c4966M,
  GhostNGram.check_neverHalts c4966M c4966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4966t_closed)⟩
noncomputable def c4967M : Machine 4 := unpackMachine4 2344643577
noncomputable def c4967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33233c8fc13307cc1ff043fccff303c00c3030c3f00c1
noncomputable def c4967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3fcfc0ff33cf3efcfbff20fc8ff20cf8cf3
noncomputable def c4967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4967tl c4967tr
noncomputable def c4967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4967t⟩
theorem c4967tl_closed : every (GhostNGram.checkLocal c4967M c4967S 1) c4967tl.values = true := by
  decide +kernel
theorem c4967tr_closed : every (GhostNGram.checkLocal c4967M c4967S 1) c4967tr.values = true := by
  decide +kernel
theorem c4967t_closed : every (GhostNGram.checkLocal c4967M c4967S 1) c4967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4967tl c4967tr (by decide +kernel) c4967tl_closed c4967tr_closed
noncomputable def c4967 : VerifiedNonhalting4 := ⟨c4967M,
  GhostNGram.check_neverHalts c4967M c4967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4967t_closed)⟩
noncomputable def c4968M : Machine 4 := unpackMachine4 2357443577
noncomputable def c4968tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c4968tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc1cff0ffc33f3cfc0ff3ffc
noncomputable def c4968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c4968tll c4968tlr
noncomputable def c4968trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbff20cf8f3ef3c83f2ff0433233c8ff2
noncomputable def c4968trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3fcfc0f3ffbffe33cff0f
noncomputable def c4968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4968trl c4968trr
noncomputable def c4968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c4968tl c4968tr
noncomputable def c4968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4968t⟩
theorem c4968tll_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968tll.values = true := by
  decide +kernel
theorem c4968tlr_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968tlr.values = true := by
  decide +kernel
theorem c4968tl_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c4968tll c4968tlr (by decide +kernel) c4968tll_closed c4968tlr_closed
theorem c4968trl_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968trl.values = true := by
  decide +kernel
theorem c4968trr_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968trr.values = true := by
  decide +kernel
theorem c4968tr_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4968trl c4968trr (by decide +kernel) c4968trl_closed c4968trr_closed
theorem c4968t_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c4968tl c4968tr (by decide +kernel) c4968tl_closed c4968tr_closed
noncomputable def c4968 : VerifiedNonhalting4 := ⟨c4968M,
  GhostNGram.check_neverHalts c4968M c4968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4968t_closed)⟩
noncomputable def c4969M : Machine 4 := unpackMachine4 2367043577
noncomputable def c4969tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cc3c03f000c3030ccc33f0
noncomputable def c4969tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f04fc1ff04cc10ff33fc0307cc1
noncomputable def c4969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c4969tll c4969tlr
noncomputable def c4969trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf3efcf80f33fcbff233cbcf20fc833e
noncomputable def c4969trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3ff0f303fc0f3c3c0cf
noncomputable def c4969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c4969trl c4969trr
noncomputable def c4969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4969tl c4969tr
noncomputable def c4969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4969t⟩
theorem c4969tll_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969tll.values = true := by
  decide +kernel
theorem c4969tlr_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969tlr.values = true := by
  decide +kernel
theorem c4969tl_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c4969tll c4969tlr (by decide +kernel) c4969tll_closed c4969tlr_closed
theorem c4969trl_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969trl.values = true := by
  decide +kernel
theorem c4969trr_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969trr.values = true := by
  decide +kernel
theorem c4969tr_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c4969trl c4969trr (by decide +kernel) c4969trl_closed c4969trr_closed
theorem c4969t_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4969tl c4969tr (by decide +kernel) c4969tl_closed c4969tr_closed
noncomputable def c4969 : VerifiedNonhalting4 := ⟨c4969M,
  GhostNGram.check_neverHalts c4969M c4969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4969t_closed)⟩
noncomputable def c4970M : Machine 4 := unpackMachine4 3586259577
noncomputable def c4970tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0304000130ff3c3fcc0007c0fc00ff300fc000c000fc303f303fc
noncomputable def c4970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33200fcb0332f00c8033230cc80032c00c8c0cd30037c00df0334c032
noncomputable def c4970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c4970tll c4970tlr
noncomputable def c4970trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff23ffcbcff2c3fc8cff20ffc8f3f2fcfc833f230fcbc3f2ccfc80ff2
noncomputable def c4970trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffc33c33cfccf3c30cfcc33c30f30c0cf3033cc3ccf0cf
noncomputable def c4970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c4970trl c4970trr
noncomputable def c4970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c4970tl c4970tr
noncomputable def c4970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4970t⟩
theorem c4970tll_closed : every (GhostNGram.checkLocal c4970M c4970S 2) c4970tll.values = true := by
  decide +kernel
theorem c4970tlr_closed : every (GhostNGram.checkLocal c4970M c4970S 2) c4970tlr.values = true := by
  decide +kernel
theorem c4970tl_closed : every (GhostNGram.checkLocal c4970M c4970S 2) c4970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c4970tll c4970tlr (by decide +kernel) c4970tll_closed c4970tlr_closed
theorem c4970trl_closed : every (GhostNGram.checkLocal c4970M c4970S 2) c4970trl.values = true := by
  decide +kernel
theorem c4970trr_closed : every (GhostNGram.checkLocal c4970M c4970S 2) c4970trr.values = true := by
  decide +kernel
theorem c4970tr_closed : every (GhostNGram.checkLocal c4970M c4970S 2) c4970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c4970trl c4970trr (by decide +kernel) c4970trl_closed c4970trr_closed
theorem c4970t_closed : every (GhostNGram.checkLocal c4970M c4970S 2) c4970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c4970tl c4970tr (by decide +kernel) c4970tl_closed c4970tr_closed
noncomputable def c4970 : VerifiedNonhalting4 := ⟨c4970M,
  GhostNGram.check_neverHalts c4970M c4970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4970t_closed)⟩
noncomputable def c4971M : Machine 4 := unpackMachine4 3586291577
noncomputable def c4971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc340c1c034f3000c0c300cc03fc
noncomputable def c4971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333c3f2c3373cd0cc8cf3
noncomputable def c4971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4971tl c4971tr
noncomputable def c4971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4971t⟩
theorem c4971tl_closed : every (GhostNGram.checkLocal c4971M c4971S 1) c4971tl.values = true := by
  decide +kernel
theorem c4971tr_closed : every (GhostNGram.checkLocal c4971M c4971S 1) c4971tr.values = true := by
  decide +kernel
theorem c4971t_closed : every (GhostNGram.checkLocal c4971M c4971S 1) c4971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4971tl c4971tr (by decide +kernel) c4971tl_closed c4971tr_closed
noncomputable def c4971 : VerifiedNonhalting4 := ⟨c4971M,
  GhostNGram.check_neverHalts c4971M c4971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4971t_closed)⟩
noncomputable def c4972M : Machine 4 := unpackMachine4 3586315577
noncomputable def c4972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333cf330fc8c3333cf3cdcc370cd030403003f03fcc034332
noncomputable def c4972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4972t⟩
theorem c4972t_closed : every (GhostNGram.checkLocal c4972M c4972S 1) c4972t.values = true := by
  decide +kernel
noncomputable def c4972 : VerifiedNonhalting4 := ⟨c4972M,
  GhostNGram.check_neverHalts c4972M c4972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4972t_closed)⟩
noncomputable def c4973M : Machine 4 := unpackMachine4 3586371577
noncomputable def c4973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40c10f04ff000c0cf00fc03fc
noncomputable def c4973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333c3f20ff73fd0cc8cf3
noncomputable def c4973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4973tl c4973tr
noncomputable def c4973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4973t⟩
theorem c4973tl_closed : every (GhostNGram.checkLocal c4973M c4973S 1) c4973tl.values = true := by
  decide +kernel
theorem c4973tr_closed : every (GhostNGram.checkLocal c4973M c4973S 1) c4973tr.values = true := by
  decide +kernel
theorem c4973t_closed : every (GhostNGram.checkLocal c4973M c4973S 1) c4973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4973tl c4973tr (by decide +kernel) c4973tl_closed c4973tr_closed
noncomputable def c4973 : VerifiedNonhalting4 := ⟨c4973M,
  GhostNGram.check_neverHalts c4973M c4973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4973t_closed)⟩
noncomputable def c4974M : Machine 4 := unpackMachine4 3586395577
noncomputable def c4974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fc8cf33fcf0fdcff40c100c03fcc0f4332
noncomputable def c4974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4974t⟩
theorem c4974t_closed : every (GhostNGram.checkLocal c4974M c4974S 1) c4974t.values = true := by
  decide +kernel
noncomputable def c4974 : VerifiedNonhalting4 := ⟨c4974M,
  GhostNGram.check_neverHalts c4974M c4974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4974t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
