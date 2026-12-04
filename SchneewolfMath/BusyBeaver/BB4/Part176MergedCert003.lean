import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2419M : Machine 4 := unpackMachine4 11689445217
noncomputable def c2419tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x247642ac40041d90ab17d5e7642ac65579d90ab10000000ca05f578007ab10000000060005580002817d5e0000a065578007ab1
noncomputable def c2419tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25579d97ab1955f7642ac40095d90ab17d5e765eac40045d90ab17d5f0642ac6557c190ab100250642ac5f57dd90ab1
noncomputable def c2419tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1142491825) c2419tlll c2419tllr
noncomputable def c2419tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabea0001e78ab28000382abca0000e08002800058e7d5f765eac6557dd97ab17d5f065eac6557c197ab10025065eac40095d97ab1
noncomputable def c2419tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2afa80ec7de022acbb2f0aafab2ecbc204aacbb2f0aafab20cbc2abea03b2f0812a80ecbc2022ac832f0812ab20cbc2
noncomputable def c2419tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37179280322) c2419tlrl c2419tlrr
noncomputable def c2419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446949041) c2419tll c2419tlr
noncomputable def c2419trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcbb248df578007617955e001d85c0001d9061704aacbb1f78000320c403abeac831f7812ab20c7deabeacbb1f780558007617
noncomputable def c2419trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f579d9065704aacbb20fc000320c94b0000cbb252c12ab20c83fabea03b20fc12a80ec83fabeac8320feafab2ec83f
noncomputable def c2419trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672057391) c2419trll c2419trlr
noncomputable def c2419trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f579d97657955f764195c0095d906570010765d95c00941906570024764195df57c190657955f064195df57dd90657
noncomputable def c2419trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x95d976570011765d95df57dd97657955f765d95e557c1976570024765d95c00441976577d5f065d95c0094197657
noncomputable def c2419trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566139770455) c2419trrl c2419trrr
noncomputable def c2419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566139741783) c2419trl c2419trr
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80128952286) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1765e0cb9d97bb210640ec832ec641803b00038000), (unpackWindows 9 3 5 0x255abea004a557beaf015600200028000), c2419t⟩
theorem c2419tlll_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tlll.values = true := by
  decide +kernel
theorem c2419tllr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tllr.values = true := by
  decide +kernel
theorem c2419tll_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1142491825) c2419tlll c2419tllr (by decide +kernel) c2419tlll_closed c2419tllr_closed
theorem c2419tlrl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tlrl.values = true := by
  decide +kernel
theorem c2419tlrr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tlrr.values = true := by
  decide +kernel
theorem c2419tlr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37179280322) c2419tlrl c2419tlrr (by decide +kernel) c2419tlrl_closed c2419tlrr_closed
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446949041) c2419tll c2419tlr (by decide +kernel) c2419tll_closed c2419tlr_closed
theorem c2419trll_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trll.values = true := by
  decide +kernel
theorem c2419trlr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trlr.values = true := by
  decide +kernel
theorem c2419trl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672057391) c2419trll c2419trlr (by decide +kernel) c2419trll_closed c2419trlr_closed
theorem c2419trrl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trrl.values = true := by
  decide +kernel
theorem c2419trrr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trrr.values = true := by
  decide +kernel
theorem c2419trr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566139770455) c2419trrl c2419trrr (by decide +kernel) c2419trrl_closed c2419trrr_closed
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566139741783) c2419trl c2419trr (by decide +kernel) c2419trl_closed c2419trr_closed
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80128952286) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 11753453217
noncomputable def c2420tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xb4f3300007cb10000000003281b4f330000081dccdeb0000028100000000001809e67000000180000ab00000281ccf3300000281
noncomputable def c2420tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xb4f3366d94cb1ccf3365194cb1002d366d94cb1002d365194cb1002d301d94cb1b4f3301d94cb1ccf3301d94cb1b4f3365194cb1
noncomputable def c2420tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3605517670841521) c2420tllll c2420tlllr
noncomputable def c2420tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2d366d9bcb1b4f336519bcb1ccf336519bcb1ccf3301d9bcb1002d3000fbcb1002d301d9bcb1b4f3301d9bcb1002d36519bcb1
noncomputable def c2420tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x50000058e9bd65000003829e66500000382002d3000eccd1ccf3366d9bcb1b4f33000037c1ccf33000037c10156500000382
noncomputable def c2420tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3183306931289265) c2420tllrl c2420tllrr
noncomputable def c2420tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3605519396326577) c2420tlll c2420tllr
noncomputable def c2420tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9e6793b28cdd2000163b28cdd205a793b28cdd205a79000ecdd29e6790000099e05a7900007db20000801d94db29e679000ecdd2
noncomputable def c2420tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5a793b36cdd20001601f6cdd2000163b36cdd205a79db28cdd205a79a328cdd29e679a328cdd200016db28cdd29e679db28cdd2
noncomputable def c2420tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 97226640850) c2420tlrll c2420tlrlr
noncomputable def c2420tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x16db28c9ee05a79a328c9ee9e679a328c9ee9e6793b28c9ee000163b28c9ee05a793b28c9ee00016a328c9ee05a79000ec9ee9e679db36cdd205a79000079ee00016db36cdd200016a336cdd205a79a336cdd29e679a336cdd205a79db36cdd29e679000ec9ee
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2786683149274578) c2420tlrl c2420tlrr
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2786639206155662) c2420tll c2420tlr
noncomputable def c2420trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9e679a336c9ee00016a336c9ee05a79a336c9ee05a793b36c9ee9e679db28c9ee0001601f6c9ee000163b36c9ee9e6793b36c9ee
noncomputable def c2420trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xccf3300007617ccdeb00007617b4f3300007617000003b28c40305a79db36c9ee9e679db36c9ee0001601d949ee000ab00007617
noncomputable def c2420trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 98167081454) c2420trlll c2420trllr
noncomputable def c2420trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x9e679db28ca4f00016db28ca4f05a79db28ca4f05a79a328ca4f9e6793b28ca4f00016a328ca4f9e679a328ca4f000163b28ca4f05a79000eca4f9e679000eca4fb4f3301d9463f000003b29bb2300005000eca2f9e66f000eca2fccf3301d9463f05a793b28ca4f
noncomputable def c2420trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 31016471) c2420trll c2420trlr
noncomputable def c2420trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5a79db36ca4f9e679a336ca4f00016db36ca4f00016a336ca4f000163b36ca4f05a793b36ca4f9e6793b36ca4f05a79a336ca4f
noncomputable def c2420trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xb4f3301d946670000066d9bb5b002d301d94667000006519bb5b0000065194b5b000003ed94b5b0000066d94b5b000003ed9bb5b
noncomputable def c2420trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2786685833628239) c2420trrll c2420trrlr
noncomputable def c2420trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xccf3366d9b667002d366d9b667b4f3366d9b667b4f336519b667ccf3301d9b667002d36519b667ccf336519b667002d301d9b667ccf3366d94667002d3000fb667002d366d94667002d365194667b4f3365194667ccf3365194667b4f3366d94667b4f3301d9b667
noncomputable def c2420trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3605517701826151) c2420trrl c2420trrr
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 94522231375) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 99479414426094) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 5 0x66d9b6519b01d9b000fb66d946519401d94db36ca336c3b36c01f6cdb28ca328c3b28c000ec0000700000), (unpackWindows 11 4 5 0x9e67905a7900016ccf33b4f33002d39e66fccdeb000ab0000500000), c2420t⟩
theorem c2420tllll_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tllll.values = true := by
  decide +kernel
theorem c2420tlllr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tlllr.values = true := by
  decide +kernel
theorem c2420tlll_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3605517670841521) c2420tllll c2420tlllr (by decide +kernel) c2420tllll_closed c2420tlllr_closed
theorem c2420tllrl_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tllrl.values = true := by
  decide +kernel
theorem c2420tllrr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tllrr.values = true := by
  decide +kernel
theorem c2420tllr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3183306931289265) c2420tllrl c2420tllrr (by decide +kernel) c2420tllrl_closed c2420tllrr_closed
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3605519396326577) c2420tlll c2420tllr (by decide +kernel) c2420tlll_closed c2420tllr_closed
theorem c2420tlrll_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tlrll.values = true := by
  decide +kernel
theorem c2420tlrlr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tlrlr.values = true := by
  decide +kernel
theorem c2420tlrl_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 97226640850) c2420tlrll c2420tlrlr (by decide +kernel) c2420tlrll_closed c2420tlrlr_closed
theorem c2420tlrr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tlrr.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2786683149274578) c2420tlrl c2420tlrr (by decide +kernel) c2420tlrl_closed c2420tlrr_closed
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2786639206155662) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trlll_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trlll.values = true := by
  decide +kernel
theorem c2420trllr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trllr.values = true := by
  decide +kernel
theorem c2420trll_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 98167081454) c2420trlll c2420trllr (by decide +kernel) c2420trlll_closed c2420trllr_closed
theorem c2420trlr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trlr.values = true := by
  decide +kernel
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 31016471) c2420trll c2420trlr (by decide +kernel) c2420trll_closed c2420trlr_closed
theorem c2420trrll_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trrll.values = true := by
  decide +kernel
theorem c2420trrlr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trrlr.values = true := by
  decide +kernel
theorem c2420trrl_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2786685833628239) c2420trrll c2420trrlr (by decide +kernel) c2420trrll_closed c2420trrlr_closed
theorem c2420trrr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trrr.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3605517701826151) c2420trrl c2420trrr (by decide +kernel) c2420trrl_closed c2420trrr_closed
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 94522231375) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 3) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 99479414426094) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 11945445217
noncomputable def c2421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cbfcf2ff0cbf332ffcc8ff31003c4fc31000c0f0313ccc7f032
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3f0f3c33cfccf0000c0c0ffffc8303e0f0f8330f
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2421t⟩
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tl.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 12009445217
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccbf3320fccbfc32fc0c83c320ccc800f13ccc4ff31030c40030000c4f0313f0c43032
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3cf0cf0fc3c00cf0333c0c0f0000c03030c0fbfcf2fcfcbfff20f0f8330f
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 12073445217
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cbfcf2fcccbfc3200ccbff32000c8ff31003c4fc31000c0f0313ccc7f032
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0cc3c3f0f3f33c00c30330c3c3efffc8303e0000c0c0f
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 12265493217
noncomputable def c2424tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f580ecbc15bd6c832f0400000032810001590ca04000321592500130642ac0004e590ab00000000060000042b218000127642ac00558000281
noncomputable def c2424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7aef96432c9ebb8007cb27aee76432c9ebbc190cb22aca0000e08002800058e5bd70cb2f056f5e72cbc10156c855f24002c2b258e
noncomputable def c2424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577762081729) c2424tll c2424tlr
noncomputable def c2424trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d906170001064185cab7e5905d60000c83120c05580076177aef9ce72c8ab79d905d67aeec8672c9ebb9f39cb27aef0ce72c8ab7c1905d6
noncomputable def c2424trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd79ce597d6f5b21965f5bd67ce597d6f5c33965f2adf9cb20bc055e59063f000ac8320bcab79f2c82f2adf0cb20bd6f580f965f
noncomputable def c2424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672057391) c2424trl c2424trr
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111916973234) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x673986727ce590c80f9642b0acb2c841903b219cb21961f2c641803b00038000), (unpackWindows 5 3 5 0x156f5bd602ac0028000), c2424t⟩
theorem c2424tll_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tll.values = true := by
  decide +kernel
theorem c2424tlr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tlr.values = true := by
  decide +kernel
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577762081729) c2424tll c2424tlr (by decide +kernel) c2424tll_closed c2424tlr_closed
theorem c2424trl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trl.values = true := by
  decide +kernel
theorem c2424trr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trr.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672057391) c2424trl c2424trr (by decide +kernel) c2424trl_closed c2424trr_closed
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111916973234) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 12329445217
noncomputable def c2425tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4f3310fcc4ff310f0c4fc31000c030313c0c43331
noncomputable def c2425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cbff323c3cbf0f23cccbf332fc0c8fc32ff0c8ff32
noncomputable def c2425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2425tll c2425tlr
noncomputable def c2425trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0033030cc0c0ffffc8303e3cfcbf3f23ffc83c3e
noncomputable def c2425trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c33cf3cf3c3fcf3c33c3ccf03c3c3f0f0c33cfccf
noncomputable def c2425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13071) c2425trl c2425trr
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2425t⟩
theorem c2425tll_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tll.values = true := by
  decide +kernel
theorem c2425tlr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tlr.values = true := by
  decide +kernel
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2425tll c2425tlr (by decide +kernel) c2425tll_closed c2425tlr_closed
theorem c2425trl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trl.values = true := by
  decide +kernel
theorem c2425trr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trr.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13071) c2425trl c2425trr (by decide +kernel) c2425trl_closed c2425trr_closed
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 12585453217
noncomputable def c2426tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f580ecbc15bd6c832f0400000032810000c48ca04055b20c9252ae50642ac0ab96590ab00000000060000041891802ae47642ac00558000281
noncomputable def c2426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7aef96432c9ebb8007cb27aee76432c9ebbc190cb22aca0000e08002800058e5bd70cb2f056f5e72cbc10156c855f24002c18958e
noncomputable def c2426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577762081729) c2426tll c2426tlr
noncomputable def c2426trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d906170001064185cab7e5905d60000c83120c05580076177aef9ce72c8ab79d905d67aeec8672c9ebb9f39cb27aef0ce72c8ab7c1905d6
noncomputable def c2426trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd79ce597d6f5b21965f5bd67ce597d6f5c33965f2adf9cb20bc055e59063f000ac8320bcab79f2c82f2adf0cb20bd6f580f965f
noncomputable def c2426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672057391) c2426trl c2426trr
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111916973234) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xce730ce4f9cb21901f396420c81d90ce590cb0f96320c01d906240038000), (unpackWindows 5 3 5 0x156f5bd602ac0028000), c2426t⟩
theorem c2426tll_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tll.values = true := by
  decide +kernel
theorem c2426tlr_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tlr.values = true := by
  decide +kernel
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577762081729) c2426tll c2426tlr (by decide +kernel) c2426tll_closed c2426tlr_closed
theorem c2426trl_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426trl.values = true := by
  decide +kernel
theorem c2426trr_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426trr.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672057391) c2426trl c2426trr (by decide +kernel) c2426trl_closed c2426trr_closed
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111916973234) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 12585501217
noncomputable def c2427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cf10fc7ff1f0c7f3100c00f000c40f1
noncomputable def c2427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc323ccbf32f337fcdf034f0dfc34c32
noncomputable def c2427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2427tll c2427tlr
noncomputable def c2427trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffefff8033fcf8cfe30fbc3e3cfbcfe
noncomputable def c2427trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3c3ff0f303fc0f0c3c0cf
noncomputable def c2427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2427trl c2427trr
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2427t⟩
theorem c2427tll_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tll.values = true := by
  decide +kernel
theorem c2427tlr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tlr.values = true := by
  decide +kernel
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2427tll c2427tlr (by decide +kernel) c2427tll_closed c2427tlr_closed
theorem c2427trl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427trl.values = true := by
  decide +kernel
theorem c2427trr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427trr.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2427trl c2427trr (by decide +kernel) c2427trl_closed c2427trr_closed
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 12585509217
noncomputable def c2428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c2428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fc37ccdff37f32
noncomputable def c2428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2428tll c2428tlr
noncomputable def c2428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cfcfe3cfbf3e33f8ffe
noncomputable def c2428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2428trl c2428trr
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2428t⟩
theorem c2428tll_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tll.values = true := by
  decide +kernel
theorem c2428tlr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tlr.values = true := by
  decide +kernel
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2428tll c2428tlr (by decide +kernel) c2428tll_closed c2428tlr_closed
theorem c2428trl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428trl.values = true := by
  decide +kernel
theorem c2428trr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428trr.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2428trl c2428trr (by decide +kernel) c2428trl_closed c2428trr_closed
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 12585517217
noncomputable def c2429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c2429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fc37ccdff37f32
noncomputable def c2429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2429tll c2429tlr
noncomputable def c2429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cfcfe3cfbf3e33f8ffe
noncomputable def c2429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2429trl c2429trr
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429tll_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tll.values = true := by
  decide +kernel
theorem c2429tlr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tlr.values = true := by
  decide +kernel
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2429tll c2429tlr (by decide +kernel) c2429tll_closed c2429tlr_closed
theorem c2429trl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429trl.values = true := by
  decide +kernel
theorem c2429trr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429trr.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2429trl c2429trr (by decide +kernel) c2429trl_closed c2429trr_closed
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 12585541217
noncomputable def c2430tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c2430tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fcf7cfdfff7f32
noncomputable def c2430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2430tll c2430tlr
noncomputable def c2430trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cfcfe3cfbf3e33f8ffe
noncomputable def c2430trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2430trl c2430trr
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2430t⟩
theorem c2430tll_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tll.values = true := by
  decide +kernel
theorem c2430tlr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tlr.values = true := by
  decide +kernel
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2430tll c2430tlr (by decide +kernel) c2430tll_closed c2430tlr_closed
theorem c2430trl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430trl.values = true := by
  decide +kernel
theorem c2430trr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430trr.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2430trl c2430trr (by decide +kernel) c2430trl_closed c2430trr_closed
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 12585549217
noncomputable def c2431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c2431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fcf7cfdfff7f32
noncomputable def c2431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2431tll c2431tlr
noncomputable def c2431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cfcfe3cfbf3e33f8ffe
noncomputable def c2431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2431trl c2431trr
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2431t⟩
theorem c2431tll_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tll.values = true := by
  decide +kernel
theorem c2431tlr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tlr.values = true := by
  decide +kernel
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2431tll c2431tlr (by decide +kernel) c2431tll_closed c2431tlr_closed
theorem c2431trl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431trl.values = true := by
  decide +kernel
theorem c2431trr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431trr.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2431trl c2431trr (by decide +kernel) c2431trl_closed c2431trr_closed
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 12585581217
noncomputable def c2432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c43f1ffc7f3100c00f0f0c40f1
noncomputable def c2432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f0cbf32f3c8ffd33f7cfd0ff7ffd
noncomputable def c2432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2432tll c2432tlr
noncomputable def c2432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffbffe00cccfef0f8f3efcfbcfe
noncomputable def c2432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2432trl c2432trr
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432tll_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tll.values = true := by
  decide +kernel
theorem c2432tlr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tlr.values = true := by
  decide +kernel
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2432tll c2432tlr (by decide +kernel) c2432tll_closed c2432tlr_closed
theorem c2432trl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432trl.values = true := by
  decide +kernel
theorem c2432trr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432trr.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2432trl c2432trr (by decide +kernel) c2432trl_closed c2432trr_closed
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 12585589217
noncomputable def c2433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c2433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fcf7cfdfff7f32
noncomputable def c2433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2433tll c2433tlr
noncomputable def c2433trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cfcfe3cfbf3e33f8ffe
noncomputable def c2433trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2433trl c2433trr
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2433t⟩
theorem c2433tll_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tll.values = true := by
  decide +kernel
theorem c2433tlr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tlr.values = true := by
  decide +kernel
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2433tll c2433tlr (by decide +kernel) c2433tll_closed c2433tlr_closed
theorem c2433trl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433trl.values = true := by
  decide +kernel
theorem c2433trr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433trr.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2433trl c2433trr (by decide +kernel) c2433trl_closed c2433trr_closed
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 12585597217
noncomputable def c2434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c2434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fcf7cfdfff7f32
noncomputable def c2434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2434tll c2434tlr
noncomputable def c2434trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cfcfe3cfbf3e33f8ffe
noncomputable def c2434trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2434trl c2434trr
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2434t⟩
theorem c2434tll_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tll.values = true := by
  decide +kernel
theorem c2434tlr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tlr.values = true := by
  decide +kernel
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2434tll c2434tlr (by decide +kernel) c2434tll_closed c2434tlr_closed
theorem c2434trl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434trl.values = true := by
  decide +kernel
theorem c2434trr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434trr.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2434trl c2434trr (by decide +kernel) c2434trl_closed c2434trr_closed
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 12649445217
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cbfcf2ff0cbf332ffcc8ff31003c4fc31000c0f0313ccc7f032
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3f0f3c33cfccf000cc0c0ffffc8303e0f0f8330f
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 12713445217
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cbf3f2003cbf332ffccbf0f2fc0c8ff31003c4fc31000c0f0313ccc7fc32
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0cc3c3f0f3f33c03f303fcc3c3efffc8303e000cc0c0f
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 14633445277
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcf1c0c80f100c3c0cf0c4cf1
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcc333fff3ef0f833e3cf8cc3
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 15337445277
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f1c3c7032f330c3100c3c0c3333c31
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30f8cf3f3cfcff
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 14633445297
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fb00303fc0f130cbc0c00c0c0cf0c7c32
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 14121445337
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3230f8cfff033c3100c000c30300f1
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 14121509357
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ef0c803ef0f80f13034c3100c3c0cf0c7c0d
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 14121589357
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfe30f80fef3f8c3df0f7c3100c3c0c03c7c32
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 14121493397
noncomputable def c2443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a6e0001701e9b80005c0000b45d2490a97d1749247a5f45d249000281749242a5e05d2490a96800081c0000000060000051741807a5a0002071e978174924
noncomputable def c2443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e8ba350152ba2e8d52f480002810000000ca040002e832812a5b45d1721e96d1745c82a5a05d1721e9681745c8001b45d17200548000281
noncomputable def c2443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1746355656) c2443tll c2443tlr
noncomputable def c2443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb45d1238a9780004ae7a4a0000e08002800048e000a05d1238054800ba5d4bd2002e974054ae8b7d10152002df452f4800b7d14bd2ba2df44a928000382
noncomputable def c2443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54ae926bf4bd2ba49afc0002e9269701520042edd2f48010bb77a5f45d12b805480076972a5e05d12b9e9781744ae2a5f45d12b92f48007697
noncomputable def c2443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102252274862) c2443trl c2443trr
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302631856693) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x517402e8ba2c0058000), (unpackWindows 6 3 5 0x1e97952f4bd202a40028000), c2443t⟩
theorem c2443tll_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tll.values = true := by
  decide +kernel
theorem c2443tlr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tlr.values = true := by
  decide +kernel
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1746355656) c2443tll c2443tlr (by decide +kernel) c2443tll_closed c2443tlr_closed
theorem c2443trl_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443trl.values = true := by
  decide +kernel
theorem c2443trr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443trr.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102252274862) c2443trl c2443trr (by decide +kernel) c2443trl_closed c2443trr_closed
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302631856693) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 14121509397
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf13337c3100c3c30f0300f1
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcf3e30fbc3e0cfbf3e
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 14121573397
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc433cc0ff30f03103fc03ff0000c3f0300cfc3f00c
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc3ffe3c0fc0f3ffc0c8303e3cff40ffd3fff433fe
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 14121589397
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffe30ffc3233f7cfdf0c4030f0c3c0c03c4c3e
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 14121509437
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7c3100c3c30f0f00f1
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3e33fc33ef0c8c3ef0f8f3e
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 14121589437
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff8c3e0ffbffef3f40f133f7c3c00c3c30f0c7c32
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 14121597437
noncomputable def c2449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0c8c3ef3fccfdf0c40f133f0030f0c3c3cf3f3cfd
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2449t⟩
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  decide +kernel
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 14121477537
noncomputable def c2450tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc3f3f003fc30ff00cfc333f0000c03030cc0c0f3f0
noncomputable def c2450tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f3c0fc0c3f330fccc0f3f03ccffc0fff0fffc0c0fc
noncomputable def c2450tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2450tlll c2450tllr
noncomputable def c2450tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffc33ff0f3fcfcff00ffcf0ff033fc00ff303fc30ff333fc
noncomputable def c2450tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc700f103fc70ff1ffff0f0310fff33ffc3fff000f1
noncomputable def c2450tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c2450tlrl c2450tlrr
noncomputable def c2450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c2450tll c2450tlr
noncomputable def c2450trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cd3cf34c0cdf0334f0cdfffc400cd0ffc73ff13ffc700cd
noncomputable def c2450trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f8ffcdfff37f032f3f343fcd03f370fcd33f373fcd
noncomputable def c2450trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2450trll c2450trlr
noncomputable def c2450trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fffffe000ff003f0fffb3ffeccff8f3fefcff8fffe
noncomputable def c2450trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3ff3c3fff0ff00fffc3ff
noncomputable def c2450trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c2450trrl c2450trrr
noncomputable def c2450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2450trl c2450trr
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2450t⟩
theorem c2450tlll_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tlll.values = true := by
  decide +kernel
theorem c2450tllr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tllr.values = true := by
  decide +kernel
theorem c2450tll_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2450tlll c2450tllr (by decide +kernel) c2450tlll_closed c2450tllr_closed
theorem c2450tlrl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tlrl.values = true := by
  decide +kernel
theorem c2450tlrr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tlrr.values = true := by
  decide +kernel
theorem c2450tlr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c2450tlrl c2450tlrr (by decide +kernel) c2450tlrl_closed c2450tlrr_closed
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c2450tll c2450tlr (by decide +kernel) c2450tll_closed c2450tlr_closed
theorem c2450trll_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450trll.values = true := by
  decide +kernel
theorem c2450trlr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450trlr.values = true := by
  decide +kernel
theorem c2450trl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2450trll c2450trlr (by decide +kernel) c2450trll_closed c2450trlr_closed
theorem c2450trrl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450trrl.values = true := by
  decide +kernel
theorem c2450trrr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450trrr.values = true := by
  decide +kernel
theorem c2450trr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c2450trrl c2450trrr (by decide +kernel) c2450trrl_closed c2450trrr_closed
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2450trl c2450trr (by decide +kernel) c2450trl_closed c2450trr_closed
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 14121509537
noncomputable def c2451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1ffc40f1fff3c31f3c7cfc0ff3c3c00c03f033f0ffc
noncomputable def c2451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe33fbcfefffbc3e3cfbc32f337fcd30fbf3e
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2451t⟩
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  decide +kernel
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 14121557537
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff0f0310fff3f3fc03ff0fffc0cff0f0fcfc3f00ff0000c3f030fc0f0f3fc
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfffffff3c3fc3ffefc0fff0ff0c0f8fffdfc0cbf0fd03fc4f0fd3cff433fe
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 14121589537
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff30f8cfef3f7ffdf0cbcfe
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 14121597537
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff30f8cfef3f7ffdf0c8ffe
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 14121509557
noncomputable def c2455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3e33fc33e30fbc3e3cfbccdf3c4ccd03c4030f0f3c3133c7c32
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2455t⟩
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  decide +kernel
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 14121589557
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 15401493377
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ef0c803ef0fbc3103c7c0c00c0c0c30c7c0d
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 15401493397
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fcc3e00ffc3ff037c3103c7c0c00c0c0c30c7c32
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 15401573377
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3e33fc33e30fbc3e3cfbc3d33c7cf1f0c40303333ccc03c7c32
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 15401573397
noncomputable def c2460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33fc33f30fbc3e3cffc3d33c7cf1f0c40303333ccc03c7c32
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2460t⟩
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  decide +kernel
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 18345445337
noncomputable def c2461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc03f0ffc3103c4c0c00c000cf033c32
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2461t⟩
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  decide +kernel
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 18345445377
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cc3ef0fbc3ff0cbc3103c7c0c00c0c0c30c403e
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 18345445397
noncomputable def c2463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc03f300fc0330fcc3e03c7c32f0300300030c0cf0c4003
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2463t⟩
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  decide +kernel
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 18345445597
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc0f1f0cbc3c00c0c3cf0c4c3e
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 18665501217
noncomputable def c2465tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1cc30a040006b9c28101560000a05f7a8f5c8f07deb1d723c000000032817debc8c63a1f7a8e318e87deb18c63a1f7a80038e800000000601f7480001807dea01c63a1f7aeb918e8
noncomputable def c2465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5bef18c75540fbf231d555bee38c75556fb8071d5503ee38c75540fbc631d5501571d738f40558f5ce3d00011d738f4002eb9cc2d03ee000f4956fb8003d2500003d738f40fb8071d55
noncomputable def c2465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 121210389) c2465tll c2465tlr
noncomputable def c2465trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbce626c80028f5c9f22aca0000e08007f23ae5d2adfc8eb974002800058e001f18eb9740078e3ae5d2ade38eb974007807ae5d03efae475556fbeb91d552ade01eb974ab7c63ae5d
noncomputable def c2465trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfbc63aaf303efc8eabcc0fb807aaf3001f1d72f3c0fbeb9cae303ee38eabccab78000b9f001fce62f3c00073137975bee000120c05580077970001ae4de5c0078f5cbcf
noncomputable def c2465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745916914) c2465trl c2465trr
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579459747157) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ae723ae0f5ce47518e871d007ae731ae47918c6311c6201c40018000), (unpackWindows 7 3 5 0xb7dc0fb956f001e02ac0028000), c2465t⟩
theorem c2465tll_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tll.values = true := by
  decide +kernel
theorem c2465tlr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tlr.values = true := by
  decide +kernel
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 121210389) c2465tll c2465tlr (by decide +kernel) c2465tll_closed c2465tlr_closed
theorem c2465trl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465trl.values = true := by
  decide +kernel
theorem c2465trr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465trr.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745916914) c2465trl c2465trr (by decide +kernel) c2465trl_closed c2465trr_closed
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579459747157) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 18665509217
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3c30f0c4cf1
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fff3ef0f833e3cfbc33
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 18665581217
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c3c30f0c43f1
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fccfefff7c3230f8ffe
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 18665589217
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc33f0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 18665597217
noncomputable def c2469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  decide +kernel
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2470M : Machine 4 := unpackMachine4 18985445337
noncomputable def c2470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc30ff0c3cc33fc0c0cc33f30c0f033f00c03030300c000c0000c3c030fc0c
noncomputable def c2470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c7f0323ccc4f0313f0c4ff313ff30f3ccfcf30fccc3c333f0ccff333ffcc
noncomputable def c2470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c2470tll c2470tlr
noncomputable def c2470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cffcf3fcccff033ff0cfff330c0fbf3f2fffcbf0f2fcccbff32ff3c83c3e
noncomputable def c2470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffcf3ff3f3fffcfffcfffff3f3c3fffc3ffffcff03ffccfff0ff
noncomputable def c2470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c2470trl c2470trr
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2470t⟩
theorem c2470tll_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tll.values = true := by
  decide +kernel
theorem c2470tlr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tlr.values = true := by
  decide +kernel
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c2470tll c2470tlr (by decide +kernel) c2470tll_closed c2470tlr_closed
theorem c2470trl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trl.values = true := by
  decide +kernel
theorem c2470trr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trr.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c2470trl c2470trr (by decide +kernel) c2470trl_closed c2470trr_closed
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 18985445377
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cf1f3c7c3100c0cccf3300f1
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fff3ef0f833e3cfbc33
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 18985445597
noncomputable def c2472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0cbcfc00c0cfcf0c7c33
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2472t⟩
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  decide +kernel
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 20521445237
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30f8cffc3c7c3103c7c323f303cccf300cc00c000cc333fcc
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 20521469257
noncomputable def c2474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3e33ffc3203370cd00f80f130c7c313f300300f333ccff330f1
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2474t⟩
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  decide +kernel
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 20521509257
noncomputable def c2475tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x164001ecd62f90007b350000000ca0405480002818be20000a040002da32812d5f65b6510b5780ed9447c5f65b651000280ed92400000000600000596d1807c5e03b6510002d96d954
noncomputable def c2475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a7b2df662f8aecb7d98be27b2df662f880077d9abe2001df66af89ecb7d98be4bb2ecd4054aecbb350164bb2ecd62f91ecbb3501527b2ecd40591ecbb35abe47b2ecd6af92ecbb35
noncomputable def c2475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953058482997) c2475tll c2475tlr
noncomputable def c2475trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c5e03d9728b5780f65ca2d5f65da2b8b5780f68ae7c5f65da2b800280f65ca000b65daa98002d96d48e7c5e0002279f128000382016abb2df64a928000382000a0001239f1780f68ae
noncomputable def c2475trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2af8aecb6bf016abb2dafc05a9ecb6bf8be27b2dafeaf89ecb6bf8be2bb2dafeaf8800769700007b2da5c05480076977c5f65d9728b57d9765ca8be2001da5c0002ecb697
noncomputable def c2475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764896714) c2475trl c2475trr
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2952973301721) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x165d807b596d5d967b2c0038000), (unpackWindows 8 3 5 0x16b57c62f896af7c5e02a40028000), c2475t⟩
theorem c2475tll_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tll.values = true := by
  decide +kernel
theorem c2475tlr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tlr.values = true := by
  decide +kernel
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953058482997) c2475tll c2475tlr (by decide +kernel) c2475tll_closed c2475tlr_closed
theorem c2475trl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475trl.values = true := by
  decide +kernel
theorem c2475trr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475trr.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764896714) c2475trl c2475trr (by decide +kernel) c2475trl_closed c2475trr_closed
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2952973301721) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 20521589257
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f40ff1303f4f031000c00ff00cf3000f1
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ffe3c3fc303e3fff7f0320cfc833fe
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 20521453277
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff33c3103c73cc00c30300f30fcc
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03fb0fe33fcc3ef3c4c0df0cbc3e
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 20521509277
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4fcc00c03cccf33fcc
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0fe33fcc3ef0c803ec0f80fe
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 20521589277
noncomputable def c2479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3f8cff30f8c3df0c80fe03c7fccf0c73cc00c03cc3f330f1
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  decide +kernel
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 20521469297
noncomputable def c2480tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ccf0f3033ccc0f33f3f000f30c3ccccfc3c3f00cfc303f0000c003f030fc0f3f0
noncomputable def c2480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cdfffc430cdcffc7cff10ffc4fff1c3fc700f103fc4f031fcf333031003c4cff1
noncomputable def c2480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2480tll c2480tlr
noncomputable def c2480trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fef00f8303efc0cbffcd3c0c8c03ecff37cfcd0ff370fcdfc3340fcd33f34ffcd
noncomputable def c2480trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff0c3fcc0fff03ff30ff003fcf3fefcff833fe30ffbc3feccffb00ff
noncomputable def c2480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c2480trl c2480trr
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2480t⟩
theorem c2480tll_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tll.values = true := by
  decide +kernel
theorem c2480tlr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tlr.values = true := by
  decide +kernel
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2480tll c2480tlr (by decide +kernel) c2480tll_closed c2480tlr_closed
theorem c2480trl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480trl.values = true := by
  decide +kernel
theorem c2480trr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480trr.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c2480trl c2480trr (by decide +kernel) c2480trl_closed c2480trr_closed
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 20521477297
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033cc
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 20521533297
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff0320c0f8c0ff3c0c400f1000c033f00cf300ffd
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 20521557297
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc03f30fff03c33033cc3cfc00ff0000c0f0f00cfc03ff0
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff4f3fd03ff43ffd03fc4f0fd3ff30f031003c433fd
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff3c3fff0fff00fff03f0c0f833fe0fff8c0ff
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffffcfff0fffcfffffcffc0ffff0ffc33ff3cffccfff
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 20521445337
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313fcc433cc000c00c3003c303fcc
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0f0f8f0ff3f3fffff2ff0cbff32fcfc8303e
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 20521453377
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc4f3f1003c4f0f1fc3c7f3cc3c0c433cc000c3c0303cf33f031
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffffcf8f0fefc3f80f3e0fcf8303efc037f032fc0f8ff3e
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 20521461377
noncomputable def c2486tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f00cfc333f03cfc0c3f0000c003f0c0fc3c3f0
noncomputable def c2486tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7c0313c0c40031ccf30f3ccfcf330031
noncomputable def c2486tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2486tlll c2486tllr
noncomputable def c2486tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1c3fc4cff1f3fc7f3f10cfc733f13cfc40ff1
noncomputable def c2486tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400cdc0337c00d3ffc7fff100037f00d
noncomputable def c2486tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2486tlrl c2486tlrr
noncomputable def c2486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2486tll c2486tlr
noncomputable def c2486trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcdc3f34cfcdf3f37c3cd00f3703cd30f340fcd
noncomputable def c2486trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf8303e03cfb30323ff37ffcd0c0cbf032
noncomputable def c2486trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c2486trll c2486trlr
noncomputable def c2486trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8f0fefc3f8ff3ef3cf83f3ecfcfbff3e
noncomputable def c2486trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ffc0ff3c3ff00ff3cffbf3fe003fcc0ff
noncomputable def c2486trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c2486trrl c2486trrr
noncomputable def c2486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c2486trl c2486trr
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2486t⟩
theorem c2486tlll_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tlll.values = true := by
  decide +kernel
theorem c2486tllr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tllr.values = true := by
  decide +kernel
theorem c2486tll_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2486tlll c2486tllr (by decide +kernel) c2486tlll_closed c2486tllr_closed
theorem c2486tlrl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tlrl.values = true := by
  decide +kernel
theorem c2486tlrr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tlrr.values = true := by
  decide +kernel
theorem c2486tlr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2486tlrl c2486tlrr (by decide +kernel) c2486tlrl_closed c2486tlrr_closed
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2486tll c2486tlr (by decide +kernel) c2486tll_closed c2486tlr_closed
theorem c2486trll_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trll.values = true := by
  decide +kernel
theorem c2486trlr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trlr.values = true := by
  decide +kernel
theorem c2486trl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c2486trll c2486trlr (by decide +kernel) c2486trll_closed c2486trlr_closed
theorem c2486trrl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trrl.values = true := by
  decide +kernel
theorem c2486trrr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trrr.values = true := by
  decide +kernel
theorem c2486trr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c2486trrl c2486trrr (by decide +kernel) c2486trrl_closed c2486trrr_closed
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c2486trl c2486trr (by decide +kernel) c2486trl_closed c2486trr_closed
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 20521493377
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f8f0fffc0c8303e03cf800f10cfc433cc000c0f00c3c0c7f00d
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 20521501377
noncomputable def c2488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc4000d0cfc4ff31003c40ff13f0c400313c0c433cc000c003f00ff30f331
noncomputable def c2488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cd3fc37f30d0fc37ff0d0cc34fc0dff0340c0d3c037f00d0f034f30d
noncomputable def c2488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2488tll c2488tlr
noncomputable def c2488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cbf3f2ffccbfc32fcccbf0f2fc0cbffcd0c0cbf3cdff334f3cd3ff343c32
noncomputable def c2488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff3c3fcfffe003fcfcff3cff8fcfe0cff80f3e0c0f83c3e3c3f83ffe
noncomputable def c2488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c2488trl c2488trr
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2488t⟩
theorem c2488tll_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tll.values = true := by
  decide +kernel
theorem c2488tlr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tlr.values = true := by
  decide +kernel
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2488tll c2488tlr (by decide +kernel) c2488tll_closed c2488tlr_closed
theorem c2488trl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trl.values = true := by
  decide +kernel
theorem c2488trr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trr.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c2488trl c2488trr (by decide +kernel) c2488trl_closed c2488trr_closed
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 20521509377
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f1fc03400f10cfc4f3f1fcf30f031000c033cc3cf33f031
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ffff3e3c3fbf0fe03cf83f3e0c0f8f03efc0f8ff3e
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 20521517377
noncomputable def c2490tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c4f3ccfcf33f0cc000c030cc3c33033cc
noncomputable def c2490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc034f3f1fcfc7f0f1003c430f13c3c433f1
noncomputable def c2490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2490tll c2490tlr
noncomputable def c2490trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8f33efccf8033e0c0f8f03efc0f8333e
noncomputable def c2490trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fff03f3c3fff0fe3fcfbff3e3c3f8f03f
noncomputable def c2490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2490trl c2490trr
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2490t⟩
theorem c2490tll_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tll.values = true := by
  decide +kernel
theorem c2490tlr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tlr.values = true := by
  decide +kernel
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2490tll c2490tlr (by decide +kernel) c2490tll_closed c2490tlr_closed
theorem c2490trl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490trl.values = true := by
  decide +kernel
theorem c2490trr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490trr.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2490trl c2490trr (by decide +kernel) c2490trl_closed c2490trr_closed
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 20521533377
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f1fc0f433f1fc0c400f13cfc4f3ccfcf33f00c000c3f0300cf30f031
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcf0fe3fcfbff3efc3fbf03e03cf8303efc3f7f0323c0f83f3e
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 20521541377
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc400f10cfc4f3f1fcf30f031000c033cc3cf33f031
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcf0fefc3f8f0ff0fcf8ff3efc0c8303e03cfbff3e
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 20521549377
noncomputable def c2493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f433f13cfc7f3f1fcf30f031000c033cc3cf3000f1
noncomputable def c2493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff3c3fbf0fe3c3fcff3e0c0f80f3e0fcfbff3e
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2493t⟩
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  decide +kernel
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 20521573377
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc7f3f1fc3c400f13c3c433f13c0c4f3ccfcf33f0cc000c0f0cc0cf33f031
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3c3f8ff3effcfbf0fe03cf8f33efccfbf03efc0c8303e0ccf83f3e
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 20521581377
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fdfcff7f0fdfc0f4f0fd0cff433f103fc4f031000c033cc003c43ff1
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff8f0ff0cff8f3fe0fff8303e03cfbfffd0fff4fffdfc0c8f0fe
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 20521589377
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe3c3fff0320c0f80f3e003c433f1000c033cc3c0c7f03d
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 20521597377
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe3c3fff0320c0f80f3e003c433f1000c033cc3c0c7f03d
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 20521461397
noncomputable def c2498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5ea80000a074de80ef8d001560000a051aa0000281c23403be340abd00ef8d0000000006000003ecf180000a03becb26bd00ef8d0
noncomputable def c2498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x559df6d3d6e10001f4f51358007d3d5cd6001f4f66bd0000a1d0000000ca0400059e3281c23400028774de8000a1d
noncomputable def c2498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1913944801921) c2498tll c2498tlr
noncomputable def c2498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001638ab28000382d50a0000e0bb42800038244d677c67a57359df19e92af403bdb65b841df19e9015677c67a57a69df1c75
noncomputable def c2498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1df679746a8001de5d7aa00077976f68001de5e6b980ef5c65e9a001fafb08980ef5c62ae603bd7180558007797
noncomputable def c2498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736949646) c2498trl c2498trr
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3632469570629) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df67d9e03bc0038000), (unpackWindows 18 3 5 0x34decd7a2af5846b4dc37b45ea88d526b99573c226bd35735a26b0156dc200028000), c2498t⟩
theorem c2498tll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tll.values = true := by
  decide +kernel
theorem c2498tlr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlr.values = true := by
  decide +kernel
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1913944801921) c2498tll c2498tlr (by decide +kernel) c2498tll_closed c2498tlr_closed
theorem c2498trl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trl.values = true := by
  decide +kernel
theorem c2498trr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trr.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736949646) c2498trl c2498trr (by decide +kernel) c2498trl_closed c2498trr_closed
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3632469570629) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 20521493397
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c034fc0d003c4fc313fcc403f10ff303c0c0cf300cf0000c000f00c030f031
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fcffff03cfc3cfe000fcf0ff0f0fbfff20c0fbff32fc0cbfc32fcfc830fe
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 20521501397
noncomputable def c2500tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f13f0c4f3313fcc43fcc000c403f0000c00cf00cf30f031
noncomputable def c2500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0d3c334330d3cc343f0d030343c0d00034300d3c034fc0d
noncomputable def c2500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2500tll c2500tlr
noncomputable def c2500trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcbfff2ffccbf0f2ff3c83c32ff0c830323cf34ffcdfc0cbf332
noncomputable def c2500trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc00ff3c3fcfcff0cff83ffe0f0f830fe0f3f80f3f
noncomputable def c2500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2500trl c2500trr
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2500t⟩
theorem c2500tll_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tll.values = true := by
  decide +kernel
theorem c2500tlr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tlr.values = true := by
  decide +kernel
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2500tll c2500tlr (by decide +kernel) c2500tll_closed c2500tlr_closed
theorem c2500trl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500trl.values = true := by
  decide +kernel
theorem c2500trr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500trr.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2500trl c2500trr (by decide +kernel) c2500trl_closed c2500trr_closed
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 20521509397
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3400f100fc4f00d0ff30f031000c00cf00cf30ff31
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0f3f80f3f3c3fc3c3efcfcbfff20c0f830fe
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 20521533397
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc4f031003c433cc0f333fcccfcf3030ccfcfc3f00c033c00030fc0c3f0f0ff3c3f0cc
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff03cfcff3f00cfc3cfe3c0fcf33f0c0f8fffdfc0c8f0fd3ccf4ff3d3cff430fe
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 20521541397
noncomputable def c2503tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36be80ef854eafa03be1536bebe1962ceafb96658b0a9dbe1962ceafaf8658b0002e593b242a7796658b00004ecf180000000006000003ecf180000a03bec936bee59962c
noncomputable def c2503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152c9db6f7abe80ef5c1dafaf8656c7abebe195b1015277db6f7abe8000a9ddafb96656c400059e32815f6a0000a040000003281dafa0002a77abee5995b1
noncomputable def c2503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2503tll c2503tlr
noncomputable def c2503trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5f56ccb3b997d5c32cee65f56001faf93b5b32cece4ed70cb3b38002becf48e000b3b3d23bb5280003822a77964d764a928000382000a00012393b58007ebe
noncomputable def c2503trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ed677c33dd7d59df0cf75f56ccb33dd3b5c32ccf75f570cb33dc054b32c9ef01530cb27bc0001df67970152001de5d7da80077970000c9d9e5d3b5b32ccf7
noncomputable def c2503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1637890330342) c2503trl c2503trr
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729474332121) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3e19cb32c9d8efb65933be13b3df6780ef8658ccb00038000), (unpackWindows 9 3 5 0x757ddafa54ed7daafab4ed602a40028000), c2503t⟩
theorem c2503tll_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tll.values = true := by
  decide +kernel
theorem c2503tlr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tlr.values = true := by
  decide +kernel
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2503tll c2503tlr (by decide +kernel) c2503tll_closed c2503tlr_closed
theorem c2503trl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trl.values = true := by
  decide +kernel
theorem c2503trr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trr.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1637890330342) c2503trl c2503trr (by decide +kernel) c2503trl_closed c2503trr_closed
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729474332121) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 20521549397
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3d003c403f13c0f43fcc000c00cf00cf30f031
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0f3f3c3fc30fefcfcbfff20c0f83cfe
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 20521573397
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d3c0c400f100fc43ccc000c00cf00c33033cc
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc033f03cfc30fe3fcf7f0320c0f83cfe
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 20521581397
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd3f3f430fd3c0f4ff3d3c3f400f100fc433cc000c00cf03c0c40ff1
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3c3fc33fe0c3f83cfe0fff8fffdfc0c80ffd0cff4f3fd0fff4303e
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 20521589397
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcf0ff0c3fbf0320c0f83cfe3c0f400f100fc433cc000c00cf03c0c4ff3d
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 20521469437
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73fc3ff3ffc33f3cfc00c3c30f0f03fc
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0f8c3e33ffccd03c70f13337c32
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 20521477437
noncomputable def c2509tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3f3f003fc03ff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c2509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33400f103fc4f0cd3cff3f3fc3c3f3f0fc0cff0f031
noncomputable def c2509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c2509tll c2509tlr
noncomputable def c2509trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffbf0320c0f833fe0ff34ffcd3cf37f3cd03f37ffcd
noncomputable def c2509trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffffc3fc03ff303ffc0ff3c3fcc3ff
noncomputable def c2509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c2509trl c2509trr
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2509t⟩
theorem c2509tll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tll.values = true := by
  decide +kernel
theorem c2509tlr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlr.values = true := by
  decide +kernel
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c2509tll c2509tlr (by decide +kernel) c2509tll_closed c2509tlr_closed
theorem c2509trl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trl.values = true := by
  decide +kernel
theorem c2509trr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trr.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c2509trl c2509trr (by decide +kernel) c2509trl_closed c2509trr_closed
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 20521509437
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ffcfff3c3133f3cfc00c3c30f0f03fc
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcf3efcf8cff30fbc3e3337ccdf0c833e
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 20521517437
noncomputable def c2511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c2511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc37cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c2511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2511tll c2511tlr
noncomputable def c2511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cfe30fbc3e3cfbf32f3cbfcdf334fcdf0cbff2
noncomputable def c2511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33f3ffbffe30fcf3f
noncomputable def c2511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2511trl c2511trr
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511tll_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tll.values = true := by
  decide +kernel
theorem c2511tlr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tlr.values = true := by
  decide +kernel
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2511tll c2511tlr (by decide +kernel) c2511tll_closed c2511tlr_closed
theorem c2511trl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511trl.values = true := by
  decide +kernel
theorem c2511trr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511trr.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2511trl c2511trr (by decide +kernel) c2511trl_closed c2511trr_closed
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 20521557437
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3203c4cfdf3f4c3e
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 20521589437
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fcc3e33f7cfdf0c83fe
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 20521597437
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3e33fbffd33f7cfdf0c8ffe
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 20521469457
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3e33ffc323337ccdc0f80f130c7c313ff00300ff33fcfff30f1
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 20521477457
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 20521509457
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7ffc00c03fc3ff3c31
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3e33fc33ef0c8c3ef0f8f3e
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 20521517457
noncomputable def c2518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4ffcfff3c3133f3cfc00c00f003f03fc
noncomputable def c2518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdf034f0d0fc7ff13037f0d
noncomputable def c2518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2518tll c2518tlr
noncomputable def c2518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffbf3e33fbcfe30fbc3efccbcf2ffc8f3e
noncomputable def c2518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3f00fcc3ff0fff3f
noncomputable def c2518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2518trl c2518trr
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2518t⟩
theorem c2518tll_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tll.values = true := by
  decide +kernel
theorem c2518tlr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tlr.values = true := by
  decide +kernel
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2518tll c2518tlr (by decide +kernel) c2518tll_closed c2518tlr_closed
theorem c2518trl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518trl.values = true := by
  decide +kernel
theorem c2518trr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518trr.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2518trl c2518trr (by decide +kernel) c2518trl_closed c2518trr_closed
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 20521589457
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3230f8ffe33f7c3103c4ffc00c03fcfff3cfd
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 20521597457
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33f8ffefff7c3230f8cff
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 20521509477
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33f8c3ef0fbcfef037c3103c4ffc00c03fcfff3c32
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 20521517477
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c00fc33f03fc
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fccfef0c8c3ef0fbcfe
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 20521589477
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfef0c8c3ef3fbc3103c4ffc00c03fcfff3c3d
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 20521597477
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfef0c8c3ef3fbc3103c4ffc00c03fcfff3c3d
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 20521445497
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3230f8cfffff3c3100c03fc3ff00f1
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 20521477537
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3433cd3cf340ff13c0c400f13c33433fc0ffc0fff03cfc000303c3c033f003fc00ffc
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 20521509537
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037ccdf3c43f1ffc7ffcf0c43fc00c03f03ff00f1
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe3ffbffe3cfbf3ef0c8c3ef0f8cfe
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 20521517537
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c03f003f3cfc
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fc37ccdff37ff103c7cf10fc7c0d
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffefcf8cfef3fbc3ef3cbff230f8f3e
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 20521557537
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffc3fff0f0310cff0f3fc000c00ff03c3f00ffc
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffff03f3c3fff0ff0c0f833fe3cff4fffdfc0c83ffe
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 20521589537
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4ffc00c03f00ff3ffc
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fccfefff7c3230fbcfe
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 20521597537
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4ffc00c03f00ff3ffc
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffccfefff7c3230f8ffe
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 20521469557
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c400f13cff3f3fccc0c7c3fc0cff303fc000c003fc30ff333fc
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cdfffc430cdcc3343ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2532tll c2532tlr
noncomputable def c2532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8303e3c0cbf032300fb3fcd3ff37cfcdc3f34cfcd0ff37ffcd
noncomputable def c2532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fff3fe0c3ff30ff0cffb33fec0ff8c3fef0ff8f3fe
noncomputable def c2532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2532trl c2532trr
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532trl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532trl.values = true := by
  decide +kernel
theorem c2532trr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532trr.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2532trl c2532trr (by decide +kernel) c2532trl_closed c2532trr_closed
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 20521477557
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 20521557557
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff40ffd3c3f400f103fc433fd3fff00ffc0fff033fc000c0f0fc3cff0f031
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffffcffc33ff3cffc3fff3c3fc3ffefc0fc303e3fff7f0320cffbf0ff
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 20521461577
noncomputable def c2535tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c4f0313cff3f3fc000c7c3f00cff303f0000c003f030fc333fc
noncomputable def c2535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0034c0cd3ffc7fff1c0037cff10ffc70ff1c03c40ff133fc73ff1
noncomputable def c2535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2535tll c2535tlr
noncomputable def c2535trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff8f3fefc0c8303e0cff8f3cdfcf3433cd3c337f0cdccf343032
noncomputable def c2535trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffffff800ffc03fc3ffecfff8cffe03ffb0ffef3ff8fffe
noncomputable def c2535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c2535trl c2535trr
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2535t⟩
theorem c2535tll_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tll.values = true := by
  decide +kernel
theorem c2535tlr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tlr.values = true := by
  decide +kernel
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2535tll c2535tlr (by decide +kernel) c2535tll_closed c2535tlr_closed
theorem c2535trl_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535trl.values = true := by
  decide +kernel
theorem c2535trr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535trr.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c2535trl c2535trr (by decide +kernel) c2535trl_closed c2535trr_closed
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 20521477577
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff34f3cd03f34f0cd003c40ff10cf3433fc0ffc0fff03cfc000303c3c033f003fc0f031
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc33fefc0c8303e03ffbc0ff
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 20521501577
noncomputable def c2537tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff31003c40c313f0c4f3310fff00031000c003f00cff0f031
noncomputable def c2537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3433cd3cf343fcd0fc34f0cd03034330d03c34fccd
noncomputable def c2537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2537tll c2537tlr
noncomputable def c2537trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f2fffcbff32fc3cbfcf20cccbf332fc0c83c32ff0c83f32
noncomputable def c2537trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc0cff3f3fcf3ff0fff800ff0f0f833fe03ff8f0ff
noncomputable def c2537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2537trl c2537trr
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2537t⟩
theorem c2537tll_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tll.values = true := by
  decide +kernel
theorem c2537tlr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tlr.values = true := by
  decide +kernel
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2537tll c2537tlr (by decide +kernel) c2537tll_closed c2537tlr_closed
theorem c2537trl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537trl.values = true := by
  decide +kernel
theorem c2537trr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537trr.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2537trl c2537trr (by decide +kernel) c2537trl_closed c2537trr_closed
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 20521509577
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0323cf37f3cdfc034f3f1fcfc433cd003c4f031fc0c4f3fc000c033fcfcff033f1
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3fff80ffe0fffbfffe3c3f8ff3effcf80f3e3c0fbf03e0fcfbf0fe
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 20521533577
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f433fdfc0f4f031003c4f0fd3cff3f0fc0cff3f03c000c3f0303c3f3f3fc
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3fff80ffe0fffbfffe3cffbf0fe0cff8303efcff7f0323c3fbf3fe
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 20521541577
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f400f1fc0f4f0fdfcff0f031000c033fc3cff3f031
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcfffeffff8f0ff0c0f80ffe3cff7f3fdfc0c83ffe
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 20521549577
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff7f03d0cff4f3fdfcff0f031000c033fc3cff000f1
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff3fffbfffe3c3fc0ffe0c0f8f0fefc3f83ffe
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2542M : Machine 4 := unpackMachine4 20521557577
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffc0c8303e03ff800f1000c033fc3c0c433fd
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 20521581577
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f0fd0cff400f1000c033fc3c0c40ff1
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0ffe0fff8303e0fff4fffdfc0c833fe
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 20521589577
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffc0c8303e03ff800f1000c033fc3c0c433fd
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 2) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 20521461597
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d94001ecd53148007b355452001ecd629b000091d0000000ca0400055a3281b2ac00024753690000281b2ac03b5f2005480002812a6c03b5f2000000001800000dab460000280edaa48a6c03b5f215690000281
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x76d5a5d369000769755a4001da5eca880ed4be2a6203b52fa29880ed4be0152001da5c002800048e2a4a0000e0ad228000382545276be364a9b00ed555015276be3653149daf8d94d9476be364002b6ad48e
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22713948981) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db56d5a03b40038000), (unpackWindows 14 3 5 0x2cab45362a6cab4936959518a6254c53652a294c5202a40028000), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22713948981) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 20521477597
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 20521493597
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f031003c40ff10ccf03f3c000c003f003fc033fc
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0fff8f0ff033fc303e3cf34ffcdfc0c833fe
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 20521501597
noncomputable def c2548tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf331000c4f0313f0c433fc000c003f003fc03ffc
noncomputable def c2548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3c334fccd3cf34330d003c40ff1030343f0d
noncomputable def c2548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2548tll c2548tlr
noncomputable def c2548trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff2fc3cbfcf2fcfcbf332fc0c83c32ff0cbff32
noncomputable def c2548trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff3f3fcf3ff03ffc00ff0f0f833fe0fff8f0ff
noncomputable def c2548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2548trl c2548trr
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2548t⟩
theorem c2548tll_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tll.values = true := by
  decide +kernel
theorem c2548tlr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tlr.values = true := by
  decide +kernel
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2548tll c2548tlr (by decide +kernel) c2548tll_closed c2548tlr_closed
theorem c2548trl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trl.values = true := by
  decide +kernel
theorem c2548trr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trr.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2548trl c2548trr (by decide +kernel) c2548trl_closed c2548trr_closed
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 20521509597
noncomputable def c2549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2af880002810000000ca04b57b66d9d47d5ed9b675005480002812d5e03b6711f5780ed9c400000000600000366d180000a03b6690002b66d9d4
noncomputable def c2549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabeb36cdf6405a9db37d9abea76cdf6405acdb37d9015336cecd6af5cdb3b35abd6001ecd40549db3b35abd676cecd6afa80077d9
noncomputable def c2549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81408641) c2549tll c2549tlr
noncomputable def c2549trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d5e03b5739f5780f6aae2d5ed9daab9f57b676aae7d5e0002278002b676aa67c4a0000e08002800048e000ad9b5238b5780f6aae
noncomputable def c2549trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabeb36cdafc05a9db36bfabea76cdafc05acdb36bfabe2001da5c0001db36972d5ed9b5739f57b66d5ce0152001da5c0004db3697
noncomputable def c2549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153792853454) c2549trl c2549trr
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562562) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 8 3 5 0xabea02d6af8beaf2d5e02a40028000), c2549t⟩
theorem c2549tll_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tll.values = true := by
  decide +kernel
theorem c2549tlr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tlr.values = true := by
  decide +kernel
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81408641) c2549tll c2549tlr (by decide +kernel) c2549tll_closed c2549tlr_closed
theorem c2549trl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549trl.values = true := by
  decide +kernel
theorem c2549trr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549trr.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153792853454) c2549trl c2549trr (by decide +kernel) c2549trl_closed c2549trr_closed
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562562) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 20521533597
noncomputable def c2550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffcffff0f031fc3f033fc000c00ff0fc0f3f3fc
noncomputable def c2550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3cffc0fff0c0f833fe3cff4fffdfc0c83ffe
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2550t⟩
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tl.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tr.values = true := by
  decide +kernel
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 20521541597
noncomputable def c2551tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaee03b5f32ebbb5f17ac2a6f17c5eb2ebbc5f17ac000a03b6a90002c5f1aa40000000060000036ad18000011ab4600a9bb5f17ac
noncomputable def c2551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaeed7c56f40549db5bb50152f8d6ed6ebb80ed5bdbaee00026753758007bb55de60000a0400000032810001568ca057758007bb5
noncomputable def c2551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2551tll c2551tlr
noncomputable def c2551trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001238a9bc5f15d52a4a0000e0af3280003825dd6f8bef14a9b80ed5d54dd676bef157759dafbc54dd6f8bef14a9bb5f15d5
noncomputable def c2551trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dd6f8be37d7759daf8df0152f8be37d375be2f8df000076d5a5c0003e35697000b1ab523805480076975de6001da5d3759daf8df
noncomputable def c2551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728421518) c2551trl c2551trr
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211500918205) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8d4edac5f16be2f8bced7c6ad6d5a03b40038000), (unpackWindows 8 3 5 0xbaee54dd779aeeb4dd602a40028000), c2551t⟩
theorem c2551tll_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tll.values = true := by
  decide +kernel
theorem c2551tlr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tlr.values = true := by
  decide +kernel
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2551tll c2551tlr (by decide +kernel) c2551tll_closed c2551tlr_closed
theorem c2551trl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551trl.values = true := by
  decide +kernel
theorem c2551trr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551trr.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728421518) c2551trl c2551trr (by decide +kernel) c2551trl_closed c2551trr_closed
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211500918205) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 20521549597
noncomputable def c2552tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaea03b6712abab66f9ac2a6af9be6b2ababe6f9ac000a03b6690002be6f9a400000000600000366d1800000f9b4600a9ab66f9ac
noncomputable def c2552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d5737ceaf4054cdf3ab54d5676ceaf57559db3abd4d56001ead57558007ab55d620000a0400000032810001368ca040549db3ab5
noncomputable def c2552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2552tll c2552tlr
noncomputable def c2552trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaead9bd738a9a80ed5ceaaea03b5738a9ab66f5ce000ad9b5238002be6d48e2a4a0000e0ab128000382000a000123aaba800089e
noncomputable def c2552trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d5737cdf5d7559db37d7015337cdf5d355cdf37d7000076cda5c0004df3697aaeaf9bd73805480076975d62001da5d3559db37d7
noncomputable def c2552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728733513166) c2552trl c2552trr
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603580934845) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4df33b66f9bdb37be6d6cda03b40038000), (unpackWindows 8 3 5 0xaaea54d5758aeab4d5602a40028000), c2552t⟩
theorem c2552tll_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tll.values = true := by
  decide +kernel
theorem c2552tlr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tlr.values = true := by
  decide +kernel
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2552tll c2552tlr (by decide +kernel) c2552tll_closed c2552tlr_closed
theorem c2552trl_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552trl.values = true := by
  decide +kernel
theorem c2552trr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552trr.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728733513166) c2552trl c2552trr (by decide +kernel) c2552trl_closed c2552trr_closed
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603580934845) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 20521573597
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc3ffe3c3fc303e3fff7f0320cff8f0fd003c40ff10fff0003003fc033fc3c0c4f3fd
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 20521581597
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd03fc4f0fd0cff4f031000c00ff00cff000f1
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ffe3c3fc303e0fff4fffdfc0c833fe
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 20521589597
noncomputable def c2555t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0fff8f0ff0c0f8fffdfc0c833fe3c3f400f103fc433fc000c00ff03c0c4f3fd
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2555t⟩
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  decide +kernel
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 21801453277
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3e33ffc323f37fcd00f83cd03c70f130c403003330ccf0c73cd
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 21801453297
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff00fccfff0c8fcdff34c3e0f340f1c3c70cc00c00ccf0c73cd
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 21801453377
noncomputable def c2558tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a46d1b3401687b46cd12fa1ed1b34cbe87b46cd12fa0007b3400000000601e9900001800168001ecd32fa0007b34
noncomputable def c2558tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1520000a05e9946d15d82e651b45761e991ed15d8cbe91b46cd1e9900075d82e64001d760b991ed15d8
noncomputable def c2558tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304133704500) c2558tlll c2558tllr
noncomputable def c2558tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a5f68b6895e9780eda252e5e03b68972f4800091d0000000ca040005a2d2814bd2000247400280eda25
noncomputable def c2558tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcbd2000df2405cda369454bd2000df252f4da369454bd203da5172f480f6945017203da5172f4da36945
noncomputable def c2558tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796676774437) c2558tlrl c2558tlrr
noncomputable def c2558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583050881) c2558tll c2558tlr
noncomputable def c2558trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a4a0000e08002da2da652a4a0000e0b2f4da2b7c9cbd203adf2405c80eb7c94bd368adf2405cda2b7c9
noncomputable def c2558trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7b472d9e97c6d14ae2e5f1b452b9e979ed14ae7a5e0001239e9780074ae2e5e001d2b8b979ed14ae
noncomputable def c2558trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c2558trll c2558trlr
noncomputable def c2558trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bd2001da5cb97da368d20152001da5c002da368d2000a03da349e9780f68d22e5e03da349e97da368d2
noncomputable def c2558trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1731b45afd2f4c6d16bfcbd31b45aff2f49ed16bf00007b45a5c00046d16974bd27b45afc05c9ed16bf
noncomputable def c2558trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501606336151) c2558trrl c2558trrr
noncomputable def c2558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745348278) c2558trl c2558trr
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302584014793) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2d1b00f68da27b440038000), (unpackWindows 8 3 5 0x1725cbde97e5e94bd202a40028000), c2558t⟩
theorem c2558tlll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlll.values = true := by
  decide +kernel
theorem c2558tllr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tllr.values = true := by
  decide +kernel
theorem c2558tll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304133704500) c2558tlll c2558tllr (by decide +kernel) c2558tlll_closed c2558tllr_closed
theorem c2558tlrl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlrl.values = true := by
  decide +kernel
theorem c2558tlrr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlrr.values = true := by
  decide +kernel
theorem c2558tlr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796676774437) c2558tlrl c2558tlrr (by decide +kernel) c2558tlrl_closed c2558tlrr_closed
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583050881) c2558tll c2558tlr (by decide +kernel) c2558tll_closed c2558tlr_closed
theorem c2558trll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trll.values = true := by
  decide +kernel
theorem c2558trlr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trlr.values = true := by
  decide +kernel
theorem c2558trl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c2558trll c2558trlr (by decide +kernel) c2558trll_closed c2558trlr_closed
theorem c2558trrl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trrl.values = true := by
  decide +kernel
theorem c2558trrr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trrr.values = true := by
  decide +kernel
theorem c2558trr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501606336151) c2558trrl c2558trrr (by decide +kernel) c2558trrl_closed c2558trrr_closed
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745348278) c2558trl c2558trr (by decide +kernel) c2558trl_closed c2558trr_closed
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302584014793) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 21865477217
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf34ff1ffc7c0dc3c43f100c3c3103c73f1
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff33fbcfeff37c3230fb003
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 22505477217
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f37c0d3fc7ff103370f10fc7c3100c0c3003c73f1
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff00fc0ffc3fccfef3fbc323f37fcd30fb033
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 21801509217
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf37f3f1fc03433cd003c433f1000c0f031fc0c4f3f1
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ffff3e3c3fbf0fe03cf83f3e0c0f8f03efc0f8ff3e
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 22185517217
noncomputable def c2562tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f100c3c31fcc7cf1
noncomputable def c2562tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8fcd3337ccd0f37fcd
noncomputable def c2562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2562tll c2562tlr
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3ffff8303fcf8c3ef0f8f3ef3fbc3f
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562tll_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tll.values = true := by
  decide +kernel
theorem c2562tlr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tlr.values = true := by
  decide +kernel
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2562tll c2562tlr (by decide +kernel) c2562tll_closed c2562tlr_closed
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 22825517217
noncomputable def c2563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f3100c00f0f0c40f1
noncomputable def c2563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2ff37c32fcc83cd0334ccdf334fcd
noncomputable def c2563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2563tll c2563tlr
noncomputable def c2563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c2563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2563trl c2563trr
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563tll_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tll.values = true := by
  decide +kernel
theorem c2563tlr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tlr.values = true := by
  decide +kernel
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2563tll c2563tlr (by decide +kernel) c2563tll_closed c2563tlr_closed
theorem c2563trl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563trl.values = true := by
  decide +kernel
theorem c2563trr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563trr.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2563trl c2563trr (by decide +kernel) c2563trl_closed c2563trr_closed
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 21801533277
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3e33ffc323ff7ffdc0f83fd03c70f130c40303333cccf0c73fd
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 21801533297
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03f33fcc3efff7c32f0f83fd33c7cf1f0c40303333ccc03c4ffd
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 21801557217
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3230f8cff0ff4ffd00c3c3103c7ffd
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 21801589217
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc303e03ff833fd000c0f031003c7f032
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 22185597217
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbffdf0c83fdfcf7cfd3ff7ff1f3c43f1fcc40300cc3c3103c7c3d
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0f0fcfff3fbf3e33fbc3effc8c3e3cf8ffe
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 22825597217
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd03c43f100c03f0f0c7c3d
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f330f8cfe3ff8cff
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 23081453237
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cffcff8c3e0ff8ffef3370f13337c3100c300c03c7c32
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 23081453337
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337c3103c400c00c0c30f0c300c
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef337c3230f8ffe
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 23081453357
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff8c3e0ffbffef3340f13334c3100c300cf0c7c32
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 23081453437
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033703c00c0c3000f3c31
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3fef337c3230fb3fe
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 23081453457
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33ff3fe30f83fe3ffbccdc3c4ccdf0c4030c0f0c3103c7c32
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 23081453477
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a4a0000e080069d73e6dafda75cf9b7f1c8007e3de57e0002c7405c8007e3de57e000e367f148000281fb7803aeb3005480002818e780002a700000000180afec0000600b9e0000a9c037803aeb300000003281
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xafe275cf79e39e00075d7000a75cf79ff148007797fc7203ae7c805480077972e78001d75f95fae7b6c6afe203bf299bca8007fae0000b9eda5b3ca8000382000a000123abf8800048e000a03bf29805c80eb9f2
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2375788004226) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ae603ac0038000), (unpackWindows 15 3 5 0x1cafe39e173cfb7806f3f1c80b96f2b5fc6bf6800dfc5202a40028000), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2375788004226) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 23081453537
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c73fcc3f03fcf0c703c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3e33f8ffef0c8fcdff37ccdf034ccd0f34c3e
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 23081453557
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe30fbc3e3ffbccdf3c4ccd03c4030c0f3c3133c7c32
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 23081469217
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33ff3fe30f83fe3ffbc323337ccd03c403030c7c31c3c703e
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 23465477217
noncomputable def c2579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c0dfcc40f1f3c4f30fcc3c3000c0c300cc3c31
noncomputable def c2579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff203c8cf2f3cbfcdf0cbccd0334ccd3f37f32
noncomputable def c2579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2579tll c2579tlr
noncomputable def c2579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c3c3fffb003cc0fcfe0ff8f3e30fbc3efcf8ffe
noncomputable def c2579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffccff0ff00ff03f0cfccff
noncomputable def c2579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2579trl c2579trr
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2579t⟩
theorem c2579tll_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tll.values = true := by
  decide +kernel
theorem c2579tlr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tlr.values = true := by
  decide +kernel
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2579tll c2579tlr (by decide +kernel) c2579tll_closed c2579tlr_closed
theorem c2579trl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579trl.values = true := by
  decide +kernel
theorem c2579trr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579trr.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2579trl c2579trr (by decide +kernel) c2579trl_closed c2579trr_closed
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 24105477217
noncomputable def c2580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340f10fc43f000c0cf0f3c3c31
noncomputable def c2580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbfcdf3343cd3f37c32
noncomputable def c2580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2580tll c2580tlr
noncomputable def c2580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffec0cc3feffc8c3e33f8ffe
noncomputable def c2580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2580trl c2580trr
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580tll_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tll.values = true := by
  decide +kernel
theorem c2580tlr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tlr.values = true := by
  decide +kernel
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2580tll c2580tlr (by decide +kernel) c2580tll_closed c2580tlr_closed
theorem c2580trl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580trl.values = true := by
  decide +kernel
theorem c2580trr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580trr.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2580trl c2580trr (by decide +kernel) c2580trl_closed c2580trr_closed
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 23081493237
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c7f0cf0c4cf10c30c0cf0300f000c3030c3c0f0c
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbcfe0ffbffef0fbc3230f8ccdffc7c0df334cfe
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 23081493257
noncomputable def c2582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1c3c4f0c00c030ccc33f0c
noncomputable def c2582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33ff3fef0c8c3e0ff8ffe
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2582t⟩
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tl.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tr.values = true := by
  decide +kernel
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 23081493337
noncomputable def c2583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc33c0c00c000c303030c
noncomputable def c2583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0d03c7cf1ffc7f0d
noncomputable def c2583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2583tll c2583tlr
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffe0ff8ffe33fff3ef0f8f3effcbc32fccbcf230fbcfe
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583tll_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tll.values = true := by
  decide +kernel
theorem c2583tlr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tlr.values = true := by
  decide +kernel
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2583tll c2583tlr (by decide +kernel) c2583tll_closed c2583tlr_closed
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 23081493357
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff37f0323f3340c0d3c334f3cd3fcc4fc313ccc43f0c000c0330c3c0c400f1
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff3c3fc33fe0fff8fcff0c0fbf3f2fffcbf0f2fcccbff32ff3c83c3e
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 23081493437
noncomputable def c2585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c2585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df3c7ff1f037f313cf3f3cf0c40f1
noncomputable def c2585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2585tll c2585tlr
noncomputable def c2585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3eff37c32f3343cd3f37f32
noncomputable def c2585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffefcfbcfe0ffbffe
noncomputable def c2585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2585trl c2585trr
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585tll_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tll.values = true := by
  decide +kernel
theorem c2585tlr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tlr.values = true := by
  decide +kernel
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2585tll c2585tlr (by decide +kernel) c2585tll_closed c2585tlr_closed
theorem c2585trl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585trl.values = true := by
  decide +kernel
theorem c2585trr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585trr.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2585trl c2585trr (by decide +kernel) c2585trl_closed c2585trr_closed
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 23081493457
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7f3c00c033c3cf3c31
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0c8c3ef0f8ffe
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 23081493537
noncomputable def c2587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc30f3c3c00c00f00fc033c
noncomputable def c2587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c2587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2587tll c2587tlr
noncomputable def c2587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3eff37c323337ccd3f37f32
noncomputable def c2587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ff8ffefcf8cfef3fbffe
noncomputable def c2587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2587trl c2587trr
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2587t⟩
theorem c2587tll_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tll.values = true := by
  decide +kernel
theorem c2587tlr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tlr.values = true := by
  decide +kernel
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2587tll c2587tlr (by decide +kernel) c2587tll_closed c2587tlr_closed
theorem c2587trl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587trl.values = true := by
  decide +kernel
theorem c2587trr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587trr.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2587trl c2587trr (by decide +kernel) c2587trl_closed c2587trr_closed
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 23081493557
noncomputable def c2588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c033030f033c
noncomputable def c2588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337c0d03c7cf1ffc7f0d
noncomputable def c2588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2588tll c2588tlr
noncomputable def c2588trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2ff37c32fccbff2
noncomputable def c2588trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffffef3f83fe3ff8cff
noncomputable def c2588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2588trl c2588trr
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2588t⟩
theorem c2588tll_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tll.values = true := by
  decide +kernel
theorem c2588tlr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tlr.values = true := by
  decide +kernel
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2588tll c2588tlr (by decide +kernel) c2588tll_closed c2588tlr_closed
theorem c2588trl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588trl.values = true := by
  decide +kernel
theorem c2588trr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588trr.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2588trl c2588trr (by decide +kernel) c2588trl_closed c2588trr_closed
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 23465501217
noncomputable def c2589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03c7cf1ffc7c3100c033000c7f31
noncomputable def c2589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334fcdff37f0df03430d3c34ccd
noncomputable def c2589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2589tll c2589tlr
noncomputable def c2589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f23ccbf32f3cbff2
noncomputable def c2589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3c30ff8ffefff80ff
noncomputable def c2589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2589trl c2589trr
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2589t⟩
theorem c2589tll_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tll.values = true := by
  decide +kernel
theorem c2589tlr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tlr.values = true := by
  decide +kernel
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2589tll c2589tlr (by decide +kernel) c2589tll_closed c2589tlr_closed
theorem c2589trl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589trl.values = true := by
  decide +kernel
theorem c2589trr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589trr.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2589trl c2589trr (by decide +kernel) c2589trl_closed c2589trr_closed
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 24105501217
noncomputable def c2590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cf10fc7ff1f0c7f3100c03f000c40f1
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334fcdff37f0df03430d3c34ccd
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2590tll c2590tlr
noncomputable def c2590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3e3cfbf3e0fcbff23ccbf32f3c8c3e
noncomputable def c2590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f30ff8ffefff80ff
noncomputable def c2590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2590trl c2590trr
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2590t⟩
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tll.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tlr.values = true := by
  decide +kernel
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590trl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590trl.values = true := by
  decide +kernel
theorem c2590trr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590trr.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2590trl c2590trr (by decide +kernel) c2590trl_closed c2590trr_closed
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 23081509217
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccdf0c8cf100c3c3103c7cf1
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fe0cf8f3efcf8ffe
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 23465517217
noncomputable def c2592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37ff13037c0dfcc40f100c0330f0c7cf1
noncomputable def c2592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fcc80f2f3cbfcd3337ccd3f37c32
noncomputable def c2592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2592tll c2592tlr
noncomputable def c2592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe03f8cfef0f8f3efcfbcfe
noncomputable def c2592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c2592trl c2592trr
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592tll_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tll.values = true := by
  decide +kernel
theorem c2592tlr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tlr.values = true := by
  decide +kernel
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2592tll c2592tlr (by decide +kernel) c2592tll_closed c2592tlr_closed
theorem c2592trl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592trl.values = true := by
  decide +kernel
theorem c2592trr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592trr.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c2592trl c2592trr (by decide +kernel) c2592trl_closed c2592trr_closed
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 24105517217
noncomputable def c2593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0343f1ffc4c0dfcc40f100c03f0f0c7cf1
noncomputable def c2593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf3203cbcf23f37fcdfc34ccdf337c32
noncomputable def c2593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2593tll c2593tlr
noncomputable def c2593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe03f8cfef0f8f3efcfbcfe
noncomputable def c2593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c2593trl c2593trr
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593tll_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tll.values = true := by
  decide +kernel
theorem c2593tlr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tlr.values = true := by
  decide +kernel
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2593tll c2593tlr (by decide +kernel) c2593tll_closed c2593tlr_closed
theorem c2593trl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593trl.values = true := by
  decide +kernel
theorem c2593trr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593trr.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c2593trl c2593trr (by decide +kernel) c2593trl_closed c2593trr_closed
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 23081533237
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c3100c3030f0300f1
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0c8c3ef0f8ffe
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 23081533257
noncomputable def c2595tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1520000a04b3ab56f82cac2af5be0b0b3abd6f82cac2a03b60b0b3a80ed82c00000000602b0a800081c2cea0002072b0ab56f82c
noncomputable def c2595tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d60b7aeaf67581dababd016676aeaf61582debabd9d60001ead40598007ab59d600000a0400000032818560001ead61581dababd
noncomputable def c2595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291365053057) c2595tll c2595tlr
noncomputable def c2595trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ceaf5bd70ab0ab56f5c22cead5bd70ab0abd6f5c2000a03b669ab0a80ed5c22a4a0000e0ab028000382000a0001238b3a80ed5c2
noncomputable def c2595trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166b7adf5c0599dab7d78560b7adf5e7582deb7d79d60001da5e1581dab7d7000af5be73805480076978560001da5e7581dab7d7
noncomputable def c2595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727120334) c2595trl c2595trr
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24073124541) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf5bdab780ed5bd676ac0038000), (unpackWindows 8 3 5 0x2ceb5854059ceb0856002a40028000), c2595t⟩
theorem c2595tll_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tll.values = true := by
  decide +kernel
theorem c2595tlr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tlr.values = true := by
  decide +kernel
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291365053057) c2595tll c2595tlr (by decide +kernel) c2595tll_closed c2595tlr_closed
theorem c2595trl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595trl.values = true := by
  decide +kernel
theorem c2595trr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595trr.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727120334) c2595trl c2595trr (by decide +kernel) c2595trl_closed c2595trr_closed
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24073124541) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 23081533337
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3230f8ffe33f7c3103c4c0c00c000cf033cfd
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 23081533357
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0c8c3e3ff8cfd30f7c3df0c4030f0c3c0c03c7cfd
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 23081533377
noncomputable def c2598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc3e0ffbffef0c8cfdf3f7c3100c3c0c03c4c3e
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  decide +kernel
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 23081533397
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfdf0c40f100c3c30f030c3d
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 23081533437
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff8c3e0ffbffef3f40f133f7c3c00c3c30f0c7c32
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 23081533457
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 23081533477
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 23081533537
noncomputable def c2603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3230f8ffd33f7cfdfff4cfe
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  decide +kernel
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 23081533557
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 23081533577
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c30f0f00f1
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fe30f8cfef3f8ffe
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 23081533597
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 23081541217
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f40f100c3c31f0f7c32
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 23081549217
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef0f83fefffbcfdf0c80f100c3c3133f4c3e
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 23145557217
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 23785557217
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 23081573237
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff33c31c3303cc00c000c03333cc
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff30f83fe33f7cfdf0cb3fe
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 23081573257
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f43f1c0f7c313f33fcc03c7cccffc0ccc0fc003033c3cf03fc03cc
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8c3e33f8ffefff73fd3ff7cfdc3f4cfd0ff7c32
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 23081573277
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4c3d30c7c3103c73cc3f330cc00c00cc0f33fcc
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffcff8ffefff80fec3f803ef3f7c3230f83fe
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 23081573337
noncomputable def c2614tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330f0cfc30ccc3033c0c00c0330003030c
noncomputable def c2614tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df3c7ff1f0f7f313f33fccf0c40f1
noncomputable def c2614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2614tll c2614tlr
noncomputable def c2614trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f3f4ffdfff7f32
noncomputable def c2614trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffefcfbcfe0ffbffe
noncomputable def c2614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2614trl c2614trr
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2614t⟩
theorem c2614tll_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tll.values = true := by
  decide +kernel
theorem c2614tlr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tlr.values = true := by
  decide +kernel
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2614tll c2614tlr (by decide +kernel) c2614tll_closed c2614tlr_closed
theorem c2614trl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614trl.values = true := by
  decide +kernel
theorem c2614trr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614trr.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2614trl c2614trr (by decide +kernel) c2614trl_closed c2614trr_closed
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 23081573357
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf400f100fc4f03d0f33033cc000c00cf00c330f031
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc30fe0f3f833fe3f3f7f03203cf4ff3d3c3f4303e
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 23081573377
noncomputable def c2616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c7f3cc3c0c433cc000c0f0ccfc330f3cc
noncomputable def c2616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f7f03d3c3f4f3f13c3c7f0f10cfc7f3f1
noncomputable def c2616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2616tll c2616tlr
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fff3fe3c3fc33fe3c3fbf0fe3cff8ff3e03cf83f3e3ccf8303efc0f8333efccfbff3e
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2616t⟩
theorem c2616tll_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tll.values = true := by
  decide +kernel
theorem c2616tlr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tlr.values = true := by
  decide +kernel
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2616tll c2616tlr (by decide +kernel) c2616tll_closed c2616tlr_closed
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 23081573437
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fcc3e33f7cfdf0c83fe
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 23081573457
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3230f8ffe33f7c3103c4ffc00c03fcfff3cfd
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 23081573477
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3d0ff0ffc00c0cfcf3f3ffc
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef0c8c3ef0f83fe
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 23081573497
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3230f8ffe33f7c3103c4ffc00c03fcfff3cfd
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 23081573537
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0c8c3ef3f4ffdfff4cfe
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 23081573557
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0c40f10fc43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0c8c3e0ff4ffdfff4cfe
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 23081581217
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff43f100c3c3103c7c3d
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0c8c3e33f8ffe
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 23081589217
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbcfdf0c80f100c3c3133f4c3e
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 23465597217
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbc32fcc8ffd33f7cfdfff7c3df3c7ff1fcc40300cc3c3103c7f3d
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0f0fcff0ffbf3ef3fbc3effc8c3e3cf8ffe
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 24105597217
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0c8cfdf3f4ffd03c43f100c03f0f0c7c3d
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffe30f8cfe0ff83f3
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 24425445237
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3fff0cbc3103c40cc00c000c0f30c3e
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 24425445297
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c7c3230f83cc00c000c0333c31
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0c03f03ffcff
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 24425445497
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3f03ffcff30f80f1f0c83fc00c00fcf0c43c3
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 24745501217
noncomputable def c2630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c7c3100c033000c7f31
noncomputable def c2630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30cbf0d3037c0d3c37ccd
noncomputable def c2630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2630tll c2630tlr
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0c0fff3ffcfe3cfbf3e30fbf32f3cbff2f0fbffe
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2630t⟩
theorem c2630tll_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tll.values = true := by
  decide +kernel
theorem c2630tlr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tlr.values = true := by
  decide +kernel
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2630tll c2630tlr (by decide +kernel) c2630tll_closed c2630tlr_closed
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 24745509217
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fccbccdf037f0dff340f1f3c7c3100c0330fcc7ff1
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbc3effc8c3e3cfbffe
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 24745517217
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcf2ffcbc32f337fcdfccbc0df3c7ff1fcc40300cc3c3103c7f0d
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fc3c330ffcfe3cfbf3efff8f3f
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 24745541217
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fccbcfdf0f7f3dfff40f1f3c7c3100c0330fcc7ff1
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbc3effc8c3e3cfbffe
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 24745549217
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fccbcfdf0f7f3dfff40f1f3c7c3100c0330fcc7ff1
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbc3effc8c3e3cfbffe
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 24745557217
noncomputable def c2635tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173bbe2dac55cee7cbeb14055be2d9a15cee03b6b1573bb62dac50000000ca0400035032810000000060000045a818001560000a04055b62d9a1
noncomputable def c2635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x76c5a5cab9e5f1bb60000d8b500c0558007697000b16a1638ab99db1bb65cef9cbeb14ab28000382000a0001638ab9c5b1bb6
noncomputable def c2635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596594518725) c2635tll c2635tlr
noncomputable def c2635trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x277a9f39cbf9deb1ce72fe77a80f9cbf9dead8e72fe77abe39cbf9dea76c72de77ac5b1cb7000a03b62bc002be2d8af9dea001f2de77ae5f1cb7
noncomputable def c2635trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ae79cbe37d73be7397d72ae67cbe37cab9c72f8df5ceef8e5f5d73b9f397d7015797c5b3d73b80f97d75ceed8e5f5d73bc7397d7
noncomputable def c2635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2713051176127) c2635trl c2635trr
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73078423) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x339cc7393e72f8e5b1c80f9cbe316c4ed8e72f8e5e7cbdf16b62d01db16a00038000), (unpackWindows 5 3 5 0x2e772ae602ac0028000), c2635t⟩
theorem c2635tll_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tll.values = true := by
  decide +kernel
theorem c2635tlr_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tlr.values = true := by
  decide +kernel
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596594518725) c2635tll c2635tlr (by decide +kernel) c2635tll_closed c2635tlr_closed
theorem c2635trl_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635trl.values = true := by
  decide +kernel
theorem c2635trr_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635trr.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2713051176127) c2635trl c2635trr (by decide +kernel) c2635trl_closed c2635trr_closed
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73078423) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 24745581217
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8ffdfff7cfdfcf4cfd0ff7ff1f3c43f1fcc40300cc3c3103c7c3d
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83c3f3ffcfefcf8cfef0fbcf2ffc8c3e3cf8ffe
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 24745589217
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf2fff7f3df3f7c32ffc40f1f3c7c3100c0330fcc7c3d
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3ff3ff8cfef3f8f3e30fbc3efcfbffe
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 24745597217
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fccbcfdf0f7f3dfff40f1f3c7c3100c0330fcc7ff1
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbc3effc8c3e3cfbffe
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 24809445217
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3ff3fcbc3233c833100c3c3103c4c3e
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 24873445217
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff0330c0fc33c3fc033203cc800f1000c0f031fc0c8303e
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 25065445237
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4fcc0f333ccff330cc333300c00c000c0333ccc
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f3f0c8c3ecfcccff
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2642M : Machine 4 := unpackMachine4 25065445337
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032ff0c8fc313fcc400f10cf303fcc000c00c3003c30f031
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffcfcff0cffc0fff0f0f80ff3fcfcbfff20c0f8f0ff
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 25065445497
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0c8ffc00c0cfcf0c43f3
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 25385461217
noncomputable def c2644tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca04000352328101560000a071aa0000281d6a80000a0578d1db37e8c6b476cdfa0abc1db37e8000000006000005da91808af076cdfa35ad1db37e8
noncomputable def c2644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55b66f8e15c56d9be38711580edc4dd45603b713578d00edd5dc6b4001f4d4abc1db7d35d6b40002874055b6edc258af0001f4d571580edc4d
noncomputable def c2644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1618397366813) c2644tll c2644tlr
noncomputable def c2644trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ae276cd6fa2b89db35bed50a0000e08002800058e000b76a563b1ad366f8e9d6b4d9be3a62bc366f8e9d456d9be384abc366f8e95e34d9be3a4ab28000382
noncomputable def c2644trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31ad00ed9d3d6b403b674c0001db7697000a03b6ebd78d00ed9d30156001da5f1aa0007697c6a276cd6fb5a89db35be0000dbb520f5aa0007697
noncomputable def c2644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617220548030) c2644trl c2644trr
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3373082802401) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76dced9b6ed01db76a40038000), (unpackWindows 18 3 5 0x35ad635a5e3515e0abc6b54c6a9ad471a8af118ae255c7515e22b5c5602ac0028000), c2644t⟩
theorem c2644tll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tll.values = true := by
  decide +kernel
theorem c2644tlr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlr.values = true := by
  decide +kernel
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1618397366813) c2644tll c2644tlr (by decide +kernel) c2644tll_closed c2644tlr_closed
theorem c2644trl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trl.values = true := by
  decide +kernel
theorem c2644trr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trr.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617220548030) c2644trl c2644trr (by decide +kernel) c2644trl_closed c2644trr_closed
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3373082802401) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 25385501217
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c3100c03f000c7f31
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30cbf0d3037c0d3c37ccd
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2645tll c2645tlr
noncomputable def c2645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3efccbcf2ffcbc3e
noncomputable def c2645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83f303ffcff
noncomputable def c2645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2645trl c2645trr
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645trl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trl.values = true := by
  decide +kernel
theorem c2645trr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trr.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2645trl c2645trr (by decide +kernel) c2645trl_closed c2645trr_closed
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 25385509217
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8c3ef037ccdff37cf10fc7c3100c03f003c7ff1
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefff8cfe3cfbf3ef3f83f3
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 25385517217
noncomputable def c2647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c03f0f0c40f1
noncomputable def c2647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fc37ccdff37f32
noncomputable def c2647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2647tll c2647tlr
noncomputable def c2647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffe0fcfcfe3cfbf3e33f8ffe
noncomputable def c2647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2647trl c2647trr
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647tll_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tll.values = true := by
  decide +kernel
theorem c2647tlr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tlr.values = true := by
  decide +kernel
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2647tll c2647tlr (by decide +kernel) c2647tll_closed c2647tlr_closed
theorem c2647trl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647trl.values = true := by
  decide +kernel
theorem c2647trr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647trr.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2647trl c2647trr (by decide +kernel) c2647trl_closed c2647trr_closed
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 25385541217
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f7cfdfff40f100c03f0f0c43f1
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33f8ffe0fcfcff
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 25385549217
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdfff7c3203c43f100c03f0f0c7c3d
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f333fbcfe3ff8cff
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 25385557217
noncomputable def c2650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0cff8f3fd3fff7f032003c40ff1000c00ff03c0c4f0fd
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33ff03fcff03f3c3fcf3ff
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2650t⟩
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tl.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 25385581217
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c03f0f0c7c3d
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 25385589217
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdfff7c3203c43f100c03f0f0c7c3d
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 25385597217
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f7cfdfff40f100c03f0f0c43f1
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33f8ffe0fcfcff
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 25513445217
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f230f80f100c3c31f0c83f3
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
