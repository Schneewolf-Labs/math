import SchneewolfMath.BusyBeaver.BB4Partition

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
