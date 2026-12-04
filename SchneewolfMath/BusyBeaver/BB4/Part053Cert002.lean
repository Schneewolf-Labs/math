import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c209M : Machine 4 := unpackMachine4 21063181207
noncomputable def c209tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c40331cf3000031300c4f0c0fc30030c00000000c0cc3003cc0
noncomputable def c209tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf13f3c4ccf1f33c43cf13c3c7f0f1f03c430f1cc3c40cf1
noncomputable def c209tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c209tlll c209tllr
noncomputable def c209tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff1300f43ff1cffc4fff13cfc7f3f100fc433f1ccfc40ff1
noncomputable def c209tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd333f7f33d303f7c0fd0ccf7333d00cf4c33df0cf4f33d
noncomputable def c209tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c209tlrl c209tlrr
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c209tll c209tlr
noncomputable def c209trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff40ffd0cff733fd3cff403fd30ff4fcfd0f3f73cfdff3f7c3fd
noncomputable def c209trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e3c03b30020c3083cc23fff7fffdf3ff43ffdcfff43002
noncomputable def c209trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c209trll c209trlr
noncomputable def c209trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcce0cf3bf0ce0f338fccefcc3830ce0cc3b330e3cc38f0ce
noncomputable def c209trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03f30cff3003000fcc03ffff38c003fcf383fce3ff383003
noncomputable def c209trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c209trrl c209trrr
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249085) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c209t⟩
theorem c209tlll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlll.values = true := by
  decide +kernel
theorem c209tllr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tllr.values = true := by
  decide +kernel
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c209tlll c209tllr (by decide +kernel) c209tlll_closed c209tllr_closed
theorem c209tlrl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlrl.values = true := by
  decide +kernel
theorem c209tlrr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlrr.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c209tlrl c209tlrr (by decide +kernel) c209tlrl_closed c209tlrr_closed
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trll.values = true := by
  decide +kernel
theorem c209trlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trlr.values = true := by
  decide +kernel
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c209trll c209trlr (by decide +kernel) c209trll_closed c209trlr_closed
theorem c209trrl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trrl.values = true := by
  decide +kernel
theorem c209trrr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trrr.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c209trrl c209trrr (by decide +kernel) c209trrl_closed c209trrr_closed
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249085) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 21066381207
noncomputable def c210tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x73aa695e082aea9a57820016a695e081d571a57820ad5c695e080aea9a57820ab9c695e080ae71a57820739c695e0800029a57820000000004000001a4d100015c695e080b571a57820
noncomputable def c210tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15cb5aeae4ae72d6bab900012bc1654000416b5950001782d654002ad6bab90001782ca040002d6b281000105aca040000002281756a695e082b5a9a5782000012688a040002d6b595
noncomputable def c210tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780235274272) c210tllll c210tlllr
noncomputable def c210tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15d05aeae4ae7416bab9ad6ab5aeae4b5aad6bab9756ab5aeae4002c16bab973aab5aeae405aad6bab92baab5aeae5d572d6bab9ab9cb5aeae4b572d6bab9ad5cb5aeae6aeaad6bab9
noncomputable def c210tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2de0bab9015d782eae5d5ac16bab9abab05aeae4b5ac16bab9ad6b05aeae405ac16bab92bab05aeae5d57416bab9ab9d05aeae4b57416bab9ad5d05aeae5ceac16bab9
noncomputable def c210tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986222537401) c210tllrl c210tllrr
noncomputable def c210tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986201565881) c210tlll c210tllr
noncomputable def c210tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb2bc2ae40574af0ab9756b782eae6aeade0bab92d6b782eae6b5ade0bab92bab782eae6b575e0bab9016b782eae4b575e0bab9739d782eae6ae75e0bab9755d782eae5ceade0bab9
noncomputable def c210tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5acaf0ab9000ab5ad754b5acaf0ab973ab2bc2ae6aeacaf0ab9756b2bc2ae6b574af0ab9016b2bc2ae4b574af0ab9739d2bc2ae6ae74af0ab9755d2bc2ae4aeacaf0ab9
noncomputable def c210tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749281938105) c210tlrll c210tlrlr
noncomputable def c210tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6ab5ad754002c16b5d52d6ab5ad755ceaad6b5d5abaab5ad755d5aad6b5d5016ab5ad755d572d6b5d5ad5cb5ad756ae72d6b5d52b9cb5ad755ce72d6b5d52d5cb5ad754aeaad6b5d5
noncomputable def c210tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d5ac16b5d5ad6b05ad756aeac16b5d52bab05ad755ceac16b5d52d6b05ad755d57416b5d5ad5d05ad756ae7416b5d52b9d05ad755ce7416b5d52d5d05ad75405ac16b5d5
noncomputable def c210tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23422481877) c210tlrrl c210tlrrr
noncomputable def c210tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23401510357) c210tlrl c210tlrr
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749301971641) c210tll c210tlr
noncomputable def c210trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x756b782d756b5ade0b5d5abab782d754aeade0b5d573ab782d754b5ade0b5d5ad5d782d754b575e0b5d5755d782d755ce75e0b5d5015d782d754ae75e0b5d5ab9d782d75405ade0b5d5
noncomputable def c210trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5acaf05d5756b2bc1755ceacaf05d5016b2bc1754aeacaf05d5abab2bc1754b574af05d5755d2bc1755ce74af05d5015d2bc1754ae74af05d5ab9d2bc1756b574af05d5
noncomputable def c210trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749667797) c210trlll c210trllr
noncomputable def c210trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x73aab5adcbaaeaad6b72e016ab5adcb9d572d6b72ead5cb5adcb8aeaad6b72eab9cb5adcb8ae72d6b72e739cb5adcb8002ad6b72e000a00010280029a4d40a015cb5adcb8b572d6b72e
noncomputable def c210trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaeac16b72e73ab05adcbab57416b72e2d5d05adcb9d57416b72e016b05adcb8ae7416b72e739d05adcb8002c16b72e756ab5adcbab5aad6b72e015d05adcbaae7416b72e
noncomputable def c210trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780255278894) c210trlrl c210trlrr
noncomputable def c210trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979309487573) c210trll c210trlr
noncomputable def c210trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2bab782dcb9ceade0b72ead5d782dcb8b575e0b72e755d782dcb805ade0b72e739d782dcb80575e0b72e2b9d782dcbab5ac16b72e2d6b05adcb9d5ac16b72e000b782dcbaae75e0b72e
noncomputable def c210trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5acaf072e2bab2bc1cb9d574af072eab9d2bc1cb8b574af072ead5d2bc1cb80574af072e2b9d2bc1cbab5ade0b72e2d6b782dcb9d5ade0b72e000b2bc1cb9ce74af072e
noncomputable def c210trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949264750382) c210trrll c210trrlr
noncomputable def c210trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2baa695d109cea9a57442ad5c695d108b571a57442755c695d10805a9a57442739c695d1080571a574422b9c695d109d5acaf072eabab2bc1cb8b5acaf072ead6b2bc1cbaae71a57442
noncomputable def c210trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d5400d2bdfad50034af7eae400d2bdf2b90034af7dce400d2bdf2d50034af7c00000d2697000a001a48eb5a9a574422d6a695d109d5a9a5744201500000c0c05400d2bb7
noncomputable def c210trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949193757762) c210trrrl c210trrrr
noncomputable def c210trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987172042542) c210trrl c210trrr
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949234734894) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769701333) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1a5701a52bc0d26de0b82d6b5ac0030000), (unpackWindows 16 3 5 0xad6aead4b5ad5d573aa575405ad6ae755c5abaae739ce2b9c02b80028000), c210t⟩
theorem c210tllll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tllll.values = true := by
  decide +kernel
theorem c210tlllr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlllr.values = true := by
  decide +kernel
theorem c210tlll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780235274272) c210tllll c210tlllr (by decide +kernel) c210tllll_closed c210tlllr_closed
theorem c210tllrl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tllrl.values = true := by
  decide +kernel
theorem c210tllrr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tllrr.values = true := by
  decide +kernel
theorem c210tllr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986222537401) c210tllrl c210tllrr (by decide +kernel) c210tllrl_closed c210tllrr_closed
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986201565881) c210tlll c210tllr (by decide +kernel) c210tlll_closed c210tllr_closed
theorem c210tlrll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlrll.values = true := by
  decide +kernel
theorem c210tlrlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlrlr.values = true := by
  decide +kernel
theorem c210tlrl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749281938105) c210tlrll c210tlrlr (by decide +kernel) c210tlrll_closed c210tlrlr_closed
theorem c210tlrrl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlrrl.values = true := by
  decide +kernel
theorem c210tlrrr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlrrr.values = true := by
  decide +kernel
theorem c210tlrr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23422481877) c210tlrrl c210tlrrr (by decide +kernel) c210tlrrl_closed c210tlrrr_closed
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23401510357) c210tlrl c210tlrr (by decide +kernel) c210tlrl_closed c210tlrr_closed
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749301971641) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trlll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trlll.values = true := by
  decide +kernel
theorem c210trllr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trllr.values = true := by
  decide +kernel
theorem c210trll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749667797) c210trlll c210trllr (by decide +kernel) c210trlll_closed c210trllr_closed
theorem c210trlrl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trlrl.values = true := by
  decide +kernel
theorem c210trlrr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trlrr.values = true := by
  decide +kernel
theorem c210trlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780255278894) c210trlrl c210trlrr (by decide +kernel) c210trlrl_closed c210trlrr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979309487573) c210trll c210trlr (by decide +kernel) c210trll_closed c210trlr_closed
theorem c210trrll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trrll.values = true := by
  decide +kernel
theorem c210trrlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trrlr.values = true := by
  decide +kernel
theorem c210trrl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949264750382) c210trrll c210trrlr (by decide +kernel) c210trrll_closed c210trrlr_closed
theorem c210trrrl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trrrl.values = true := by
  decide +kernel
theorem c210trrrr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trrrr.values = true := by
  decide +kernel
theorem c210trrr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949193757762) c210trrrl c210trrrr (by decide +kernel) c210trrrl_closed c210trrrr_closed
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987172042542) c210trrl c210trrr (by decide +kernel) c210trrl_closed c210trrr_closed
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949234734894) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769701333) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 21069581207
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330833d3008f0200c433100000c033000f1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30c03fc0ff3033c3b003300cf03
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 21079181207
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0803d0cf4c0200c433100000c033000f1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff0c300ff03f300f3033038f0ec00cf03
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 21082381207
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330800e0008c023c0833103c4cc000000c000c433d
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccfcf03c30c03f300c3033c38003c00f303
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 21085581207
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330833d3008f0200c433100000c033000f1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30c03fc0ff3033c3b003300cf03
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 21098381207
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1785565400042b559500015aaca040005e0b28100010aaca040004af059500000008a04af79a578207bde695e0800029a57820000000004000001a4d100015e695e08000049a2281
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb5ad6af4057d6b5abd2bdf0ad6af4002c2b5abd015f0ad6af5ef7c2b5abd2bdf7856af4002de15abd015f7856af4af7caf0abd000b2bc2af4057caf0abd7bdf2bc2af5ef7de15abd
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90920341) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7bdf2bc1f58057de157d6015f2bc1f58af79a574427bde695d108af7caf07d6000b5ad5eb8002de157ae000b0ad5eb80029a4d40a7bdf5ad6af4002800040a000b2bc1eb80579a57442
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf400d2bdf7bd0034af7c002800692301500000c0c00000d26970150034aedc057d6b57d62bdf5ad5f58af7c2b57d67bdf7855f58057c2b57d67bdf0ad5f59ef7d6b57d6
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753731196886) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753723464381) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1a57ad6b0ad6f0a80d295e069340030000), (unpackWindows 5 3 5 0x3def2bde02bc0028000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90920341) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753731196886) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753723464381) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 21111181207
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc23c08cc20ff433d03f4c0203c40310cc4cc000000c03f003f1
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ff3c300ff33f3c0cc03cc0cffe3cf8cfec00f0c3
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 21114381207
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e0f08fc23c0833d3008cc20cc4fc000c4cc000000c00f000f1
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff03fccff0ffcf0cf03c30cc0303fb003cc0c03f
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 21117581207
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08c0203c433d3c08fc000c4cc000000c00f00331
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff33f00ff03f03fcf03c30cc033cfb003cc0f3c3
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21056789207
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20cf4c023c0803100000c03300331
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfcf03c00cc03cc0f0c3
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 21056797207
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc023c08cc200c433100000c0330033d
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30c03fc0fcf03300c303cc0c0c3
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 22339893207
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c31000c43031030c4030000000c00033000c300
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03833023cc083c020033430023c008fc02
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc303f300c3c033f00cf0033000fc0030c00ccc03
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc303f030ffc0c30cc0cf3033030c003f
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 22339901207
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c7c310cc4f31c3000310003000cc00c31
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0d0334ccdf03430df3c400d3034f0d
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fc0e3c3bf0e330bcc2f008f02fc08c0e
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff03f30ffc3ffc0f0c3f00f3033c0c03f
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 22339909207
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c433103030c00003000cc00031
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0bc020c08f023337ccd33c7cf10334c02
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc030c38f0ef308c0ef03bf0e
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff03f30ffc3f030f0c3cc0cf03fc0c03f
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 22339917207
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c313cc7f31c3000310003000cc00c31
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2f008f02fc0bccdf3c40cd3334c02
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0fc030c0f303000f003f038f0efc38c03
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3fc30c03fc0ffc3f
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 22339997207
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430310f0c4cf0000000c000330000031
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc300e0f038fc020c008f0020f008ff02
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00fcc030f00c0c03f000c30033c00ccc03
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc003f0c0fc03c333c0fcf033fc0fc3c3
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 22343045207
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00b30f13c3c7f0f1f00c400f1000000031300c430f1
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03fcc00c003f300fcc0030c038f00efc0383003
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 22346245207
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff00033000c3003300083002000000031003c4300e
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 22349445207
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc02000003103c4c0e
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 22355845227
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000000c00c4c02
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22355845247
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000000c00c4c02
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 22355845267
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc0e000f00303c4002000000c00c4c02
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 22355845287
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc003c00cc0303c4c02000000c00c4c0e
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 22355845327
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000000c00c4c02
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 22355845347
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000000c00c4c02
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 22355845367
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc0e000f00303c4002000000c00c4c02
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 22355845387
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc003c00cc0303c4c02000000c00c4c0e
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 22355845467
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000003c00c4c02
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 22355845487
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000003c00c4c02
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 22355845527
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f08f023308ff103c4cf130080313cf00fc00f000003003c030f0331
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fc03fc30f3c3c0ff303c00cc03f33bc0e3c3bf0eff38f03
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 22355845547
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000003c00c4c02
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 22355845567
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ec00cc0303c4c02000003c00c40c2
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 22355845587
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38f0230380f1000003c00c4c02
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c00cc030c0cf03
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 22359053207
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c00d000003103c4c02
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 22359093207
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c00d000003103c4c02
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 22359133207
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ec00cc0303c403d0000c0000c4c02
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 22362245207
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc0e000f0030008c02000003103c400e
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 22365445207
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc02000003103c4c0e
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 22371901207
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc0230fb00303c400d0003c0000c4c0d
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 22371909207
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc00cc0330f8c0200f800330340f10037c000000c0000c4002
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 22371917207
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ec00cc0303c4c0d0003c0000c4c02
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 22371933207
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ec00cc0303c4c3d0003c0000c4c02
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 22378293207
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c3c3e3000cf3023f00833020c0f8f002003343002030c4000000c000031003c43c02
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f0c0fc0c3ff030cf3033030c003ff0c0cfc0330c0fcc033c00ccc030f00c3303
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 22381493207
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cf0230f8f3e03c40cd000030000c4c02
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30c03f30fff03f00f3033c0f0c3
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 22387845227
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ec00cc0300c40f1000000c0330c02
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 22387845287
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fb003300c0f100000cc00c4c02
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 22387845327
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0f0c3300cf3ec00f3033c080f130080cc000030000c4c3e
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 22387845367
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0c08f0230f80f100000cc00c4c02
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c00cc030c0cf03
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 22387845387
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf03c30c303c00cc03cc0cf3e3c08c3e03c400003300313008003
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 22387845467
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fb003300c0f100000fc00c4c02
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 22387845527
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c020cc40f133c43fc3ff00fc00003c033f0031
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcc0300ff03ff3fbffe3f08c3ef0fb003
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 22387845547
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300fcffe30f8cfec00c0f10fc43fc00000fc00c4c02
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 22387845567
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff00333f8ffe300c3c20fc4c0200c400003f03fc03c4c3e
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 22387845587
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c08c3e3cf80f100000fc00c4c02
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c3cf0cf03300c303cc0f0c3
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 22391093207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0f0c3300cf3ec00f3033c080cd3008031000030003c4c3e
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 22394245207
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff0030ff8ffe300c0fe0f08c3e0fc400000c40f13008cfe
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 22397445207
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcc033ffb00300fcc0230f80f100000310fc4cfe
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 23616645207
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fc00cc03300800000c40c2
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 704693207
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccc00d0c0080031000003000cc000000d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 704709207
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cc002c008c02c0c400d0000c0000c700d
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 8384717207
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3002300cc3033000c4c00d0000330003c000300d
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 10944717207
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc33003c033c008c02c0ccc0d003700d00c40003003c00c0c4002
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 21184717207
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33300cf000fc000cc00f000000003000cc0003c00
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc034000d3003400310030030c0cc3000331
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62208) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c020c308c30d330343c0d00c343002
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fc003f300fc3c330c0cc0c33330ccc333
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62208) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 22467917207
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d0112960016a000a580b7a80089600174014a582ea6800042000000000400aa38000100ba9a0001020003cb11938
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4a52c1d0154000b0740006232c1d0001194b0740004b11281000f194a580003ca5296000000008a040004b11715
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042491744) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b811254a000a2963518002a258d46016e0149528002a252be9000a014b15405b8112c55000a294afa4002800050a
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a2588df016e0462aacb7500026cb2dd40021b2c0000a58897000188b8e0c000465838300012960e0c0028058aab
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014659) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787321228341) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x896052c4a528ca588c80890052962200200010000), (unpackWindows 5 3 5 0xb72dd402a80028000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042491744) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014659) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787321228341) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 22471117207
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150000ac7400000022810000eb34a04059800275800000000400a8380001008a1600004031198002758
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16aeb36b86b5c004e8d9000aeb36b8405c004e8d9000a013ad34b88804eb4dae22013ad34b5c004e8d9
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3372623080237) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xae2200090eab5a89d6c362e2200090e805a89d6c36ad6aeb36b84002800040a000a275b0d8b5a89d6c36
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad702759b1c05c09d66c72d702759b1cb8880569a3c450000162c00009d6697000a015a68eb8880569a3
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579203) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780269312737) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x13ac01380010000), (unpackWindows 12 3 5 0xad705ae005c56b52d6a02d6b889711c45002a00028000), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3372623080237) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579203) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780269312737) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 22474317207
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbaa8108860d49a842110005a80028602eaa0022183526800844000000000400aa38000100d49a00010235268108440
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ea484230d4ba90008c352ea404230d4000430f281016e044218005ba11086000000008a040550002c1d
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801717127264) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000383000b08634f805d005096201748842588002800050a0174044315405d2110c55000a88431740028a18d3e
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa8862fac05d0118acb01748462b2cba901106c300010861e5c0028058aab2ea40009b0cba921106c3
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10586007) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671419477) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1086050c2210422004400282108021000200010000), (unpackWindows 5 3 5 0xba2ea402a80028000), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801717127264) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10586007) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671419477) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 22477517207
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0c008300e300cc00f130034f000000033000000c4300d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 22490317207
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d30370f133c400d00c70310000c00f0000f1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc033c0ccc33c038c0ec008c02003bc0e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 22499917207
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0c008303e300cc00f130034f000000033000000c4300d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 22503117207
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa013ad34b98804eb4d0000eb34a040540002b1dcc50000acb7319800275800000008a06285800010000000000400a83800010001660009d60000368d281
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e62eb36996398bacda652e62da36996398b68da65000aeb3699405c804e8d9cc72013a36405cbacd8d10172da3634731cb68d8d1cc72eb36344002b68da65
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446118415181) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8e6200090e805400003832e62275b2da39889d6cb62e6200090e8b98d9b4cb68e6366d32da398d1b4cb6000b46d32d8b98d1b4cb6000b66d32d800289d6cb6
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1722759b1f31c89d66c7cc7346d1b1c05cd9b46c7cc7366d1b1cb9880569a38e62015a68c00009d6697000146d1a5c00059b4697000a015a68c05cd1b46c7
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510062024075) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089674) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x13ad66d28da004e759ada340010000), (unpackWindows 8 3 5 0xcc7202e63989731cc5002a00028000), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446118415181) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510062024075) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089674) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 22506317207
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf294a5a005b80029682f6e00225a3b46800042000000000400aa38000100ed1a0001020003cb59938
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1accb4740004a52d1d0001994b4740004b59715000facca5a0000000228100012d44a040550002d1d
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046817128) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000e0c05e8052a6a017a044a9a80028a5aec6000a014b57405e8112d5d000a0001428002a25aec6
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa896b3dcbda00086cb017a046af4c002805abab00012968e0c000665a3830000296a25cbda00026cb
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112386947) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 814433209653) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x896852d4b59d665994a529011200a400200010000), (unpackWindows 5 3 5 0xbd2f6802a80028000), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046817128) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112386947) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 814433209653) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 22509517207
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc00f3003f003fc000cc03f0000f00330000000030003c0033c00
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0d33034c00d0c034f00d000c400f10c30330c0fc300000d
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258816) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33300cc3c020c0f83c3e3cc3400cd3f034030d30c343002
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fcc3333cccc003f0f0ccfc333c0cc0c33330cc0333
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258816) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 23744717207
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0340310000c00f003031
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fc033030b0c2330b033
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
