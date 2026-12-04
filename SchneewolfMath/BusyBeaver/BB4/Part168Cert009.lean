import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c567M : Machine 4 := unpackMachine4 1095437597
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1333c400f130cc4cf31303c4cf3c300c4cc3c000c0c03c30cf0cc31
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c02ccc08c3cd3333403cdcc00800cd30334c30d30034cc0d33c340ccd
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c567tll c567tlr
noncomputable def c567trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cecf3383f0e0cc3b330ecfc3b300e0f03b33c2cc30b3cc20c03b3c0e
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f30fccf3f33cc3cc3333ccccf3c33cc0cc3c3300ccc0f33
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trl.values = true := by
  decide +kernel
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 1095469597
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0f43f1cfc4ff1c0c40f100c003cc0f30f1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfcce03cf0f33008c0ecff4ffdfff4cce
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1095493597
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc43ff0000c033f003fc0c03c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc33ce0ff3b300230ff40ffd33ff4300e
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1095501597
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f70fd3fc43f1cfc7ff133c40f1c3c703c00c003cc0c7cf1
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccfceff3b0f33338c0ef03bffdcff4ffd300bcce
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1095509597
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c4c33c03cf0c03c000c00f3000cf0cf3c
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00830c200ff4c3fd33ff4cf3d303f4c03d30fc4cff130cf4ccfd
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc383f0e0c03b300e0cc380fc20ff0833c20f30b3cc2ccf0b3fc2
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cc30f3cc3cc0cf3cf33b33ce0c33b30ce0f33b3fce
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1095517597
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f403fd30ff400f1000c0c03c300c40ff1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3fcecc008300e0cf3830f3
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1159373597
noncomputable def c573tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x193263db88f2c00014f6e284c000002db893147e8400000746193262db88f2c00000f6e20c00014c000193140000000000c0000004c91830000000b6c60c02864c00019314
noncomputable def c573tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x143db88b8414c50f6e22e10c7e83db8936400050b6e22e1053142db88b84a169800063d30c5a62db88f4c64c98b6e23cf193263db88f3c0169800063d30c5a63db88f4c
noncomputable def c573tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 443266394853180) c573tlll c573tllr
noncomputable def c573tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x6e2854150053224c97c6400002460c50100001b183140400006e20c5010053000001406864c000005017e84063db7621fa1088f6dd8814c7cf6e2868000000000c501
noncomputable def c573tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31fa0f6e24134c7e82db7594131fa0f6dd6504c7e82db8904d31fa0b6e240f4c7e83db8903d31fa0b6e240b4c7e83db8902d31fa0000640f4c7e800075941
noncomputable def c573tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1428222828313) c573tlrl c573tlrr
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 556423896817032) c573tll c573tlr
noncomputable def c573trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x53050000060264c140000180800160064e6957e85801939a5453166e24e6950053222db7e24014c18f6df89a1930018f99b6864c6e23e66d00531b8a151f4014c88f6df89
noncomputable def c573trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1fa1918f6e2327e86623db88c800001939561614c7db893a098000588b6e23200014b6c6303800052db88c0e0000222db1808000500000c0e000153246303800053db88c0e
noncomputable def c573trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2301773314) c573trll c573trlr
noncomputable def c573trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1fa1988f6cc760053224e559f9fa1900000c767e86622db31d9fa1918f6cc7614c7db88ba1b8531f0063e86e31fa063db8968014c88f6e25a31fa064e55998531f6e23e86e
noncomputable def c573trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14c7db893968dfa160063db9ba1931b88f6e6c53166e23db9b00531b88b6d4e864c0063db9b00014019394cdfa190064e53300001b88b6d4c00160063db9b
noncomputable def c573trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1847904515) c573trrl c573trrr
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 418832986) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 710612776838765) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0xf6e22db8a23db18f6e22db6e24c01936e23c018f6e22e24c92db193246000180000), (unpackWindows 10 3 6 0x31fa0531f7e865fa1614c580016a1930014c000140000), c573t⟩
theorem c573tlll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlll.values = true := by
  decide +kernel
theorem c573tllr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tllr.values = true := by
  decide +kernel
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 443266394853180) c573tlll c573tllr (by decide +kernel) c573tlll_closed c573tllr_closed
theorem c573tlrl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlrl.values = true := by
  decide +kernel
theorem c573tlrr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlrr.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1428222828313) c573tlrl c573tlrr (by decide +kernel) c573tlrl_closed c573tlrr_closed
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 556423896817032) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trll.values = true := by
  decide +kernel
theorem c573trlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trlr.values = true := by
  decide +kernel
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2301773314) c573trll c573trlr (by decide +kernel) c573trll_closed c573trlr_closed
theorem c573trrl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trrl.values = true := by
  decide +kernel
theorem c573trrr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trrr.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1847904515) c573trrl c573trrr (by decide +kernel) c573trrl_closed c573trrr_closed
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 418832986) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 710612776838765) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1159381597
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaf940002a640ee00065350001385ca0405400002810000000ca05dc50000a997714d9e1b52be500066d40150d9e1b500003670bb800000000600054000669477140019b52be536786d4
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x74f0de6d2a0a0000c0abe561b3ae1af9466ceb85dc561b3ae1001c03379b405419b3ac1015186ceb0515f3678535557c00194d40ee3678535557cd9e14d5dc519b3ae1
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1193732498741) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x719b3872001d86ce1cbcaacf0df4e2a2b3c37d3b8aacf0df4e000ad9c1178a8a80cdf4ee2aa0337d3800019bb716f2aa0000c08002800040e000186edc5bcaa80cdf4e
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x115f4f0d9ab557d3c366ad55f00cd9ab03b803366ad15f00cd9ab03b93c366afcaae1b3c7a000a033768ca8ae1b3c7ae2aa66cf1ebcaa99b3c7ae2ab86cf1e8002cf0dda3
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724400028794) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3894058943234) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6cf186cccd9b6709e1a03340030000), (unpackWindows 12 3 5 0x557c8af80ee7955e2aa545400757ca771402a00028000), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1193732498741) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724400028794) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3894058943234) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 1159389597
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc50100002159d140597c800018f644a23000063d9001480000050100000f856752052193e159d480000000000c00014800018f1421990001a54a102193e159d48
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4086406957e4400120063e28521948018f8a14521901a55f9100522159d419484088567506521990000628f4014818f859592102063e1656597c800001969
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 326056737249561) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14840f85621d994a200018c3e2197c001a215800053e1588760000063e14859990a00001a1a7c8640000180a231900000602000140000203804a200018c3e
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x65288018f84cc00050063e1232197c018f848c04a20063e13340864018f9218001218f8568a1486463e149f9021918f8527e14864018f9218865218f8568a
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 283743761041526) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90181428315650) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x18f84001a3e158018f000180000), (unpackWindows 16 3 6 0x2199194a201288865f4086452192194800124084052104a23197c8210200148000140000), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 326056737249561) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 283743761041526) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90181428315650) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 1159413597
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281bdd066eaae111500066cc01500000a0405419baab8000000006000540006694000066eaae0b7419baab8
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba1c033759400700cdd652a1c0337594b7bb755ba144540002664002b755ba1016edd56e86f7bb755ba1
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58020481) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5419b9746000066e5c58a888006536ba2200194da2a980003022dd003363a6f7400cd8e92a0a0000c08002800040e
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba2203372ac00280cdca32a2203372acb7b99ba456bdd066e5d1800299ba456016e66e915af7b99ba456
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787079731014) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549420265) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x337403340030000), (unpackWindows 11 3 5 0x17bdcb7b80b7ba2254451155ee82dd002a00028000), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58020481) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787079731014) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549420265) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 1159429597
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd03334cc3130cc400f1330f0c33c000c00c30300f0c031
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc3c0e00f3830f3cc30b3cc2cf0080302ccc08300e
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 1159437597
noncomputable def c578tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf0033c30cf0c03c000c0033003cc0cc3c
noncomputable def c578tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc40cf1333c400f1330c4c33133cc4c0f1
noncomputable def c578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c578tlll c578tllr
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30b3302cfc0b3002033370ccdcf00800cd30c34cf0dc3037000d300340c0d3303700cd
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033b3f0e0033b330ecf038330e0fc3b300eccf08300ecf30b30c2033083cc200f083c0e
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cc0cf30f3cc30f300cccc333cc3cc3c330c0cf3033000cf3cce00f38c3ce300cf3c33
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c578t⟩
theorem c578tlll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlll.values = true := by
  decide +kernel
theorem c578tllr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tllr.values = true := by
  decide +kernel
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c578tlll c578tllr (by decide +kernel) c578tlll_closed c578tllr_closed
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 1159469597
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cc008300e00f3800f1000c0c03c300c400fd
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 1159493597
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f4c031003c40ff103fc03ff0000c003f00cfc0c03c
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f300f3833ce0ff3b300230ff40ffd33ff4300e
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 1159501597
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4c03df00f4f3f100fc433f1fcfc4f0f1003c430f1300c40030300f3c03cf00c7f0f1
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f30c3ccf0f33cf3803ce0cf3bf3ce3c33bf00e0c338300ef03f730023c03bf0ce
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 1159509597
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c4c33c03cf0cf3ccfcc0c03c000c00f300fcc0033c
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfd333f400fdc03f40cfd300f4c33d033c4ccf130fc4cf3d
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e0cc3833c2ccf08300ecf30803c20c30b30c20f308c3c2
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cc30f3cc3cc0cf3cf33803ce0fc3b3f0ecc338c3ce
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 1159517597
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3d003f4cff1033c4c3f1300f4cf3c300c4c03c000c00f3003cf000f1
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00803c203ff70ffd33ff403fdc0ff70cfd303f40cfd333f4c3fd
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3b3fce30f3b33ce03f3b30cecf338300e0ff0b3fc20fc3803ce
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff3ccfcc0ff333fcc03f330fcc3cf3cc3cc0cf3cf3cc33f3
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 10183365597
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf00fcc0ff30c3cc3fc20c0380cf3cc0080f31003c40f3c000c0c03c300c433c2
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 11463365597
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc4cc3c000c00c30300f0cf3c
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0f03830f30f3cf33c2cf0080f02cfc08300e
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 391557217
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e000cc02003700d303b0f133c703100c303003c7cf1
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 8263557217
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f00033000c3003300373002000c0c031003c4300e
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21063557217
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003000ff00030c03830ce3000c03f130034c031000c000f0003c73002
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 21191557217
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c303100c0c3003c00f1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccef338033c334c02003700d0334c0e
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1031557217
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00f0c3c00f1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c02ffc400dc034c0e
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 7573217
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f100cc03330000c03030cc0c33330
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc38300ecc038330e03334cccd3003400cd303373002
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 71597217
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f003300fc0e3008c0e000c00d33c7cf103c4030c0c3031c3c700d
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 135597217
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033008c0e000f0f1003703100c003103c700d
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 7879597217
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c000fcc008f0020c038c00d0c0343031000c0c031003c4c002
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 20679597217
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0c33830033c008c002cc008300e3003400f100fc4c031000c000f00c0c4300d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 263597217
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300cc023038003c3c400d00c303103c700d
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 391597237
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0000c300c4c00d
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 391597257
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c03800f1000340031000c0000c300c4c00d
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 391597277
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00f30020000830020c03800f1000340031000c0000c300c4c00d
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 391597297
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cc008300e0000c00f1000c0000c300c4c00d
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 391597337
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0000c300c4c00d
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 391597357
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c03800f1000340031000c0000c300c4c00d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 391597377
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00f30020000830020c03800f1000340031000c0000c300c4c00d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 391597397
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cc008300e0000c00f1000c0000c300c4c00d
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 391597437
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d33034cc3130cc400f10f0c0003c000c03030030c0c031
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3c0e0c00c3c03ccc0b30c2003373002cf008300e
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 391597477
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c00c3002cc008300e003c4000d000c0003c300c4c00d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 391597497
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0003c300c4c00d
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 391597537
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0c00cc00dcc008300e300c400f1000c000f0000f003f1
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 391597557
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0003c300c4c00d
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 391597577
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d30c3400f130034cc0d330c40331000c0003c300c4c331
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c3c0e0c00c0c030c30b30c2cf00b330200308300e
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 391597597
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c00d003c4c0f1033c4033c30cf0003c000c00330300f0c031
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc30c30f30c30330c3003cc00c330e0c03b300eccc3800c3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 455597217
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c00c3002cc008300e003c4000d000c00031300c4c00d
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 519597217
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c000e0c00b30020c038000d30034c031000c00031003c40002
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 8263597217
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c300e0c00cc00d000c0c031003c73002
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 21063597217
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000ff30020c03830ce003c403f1000c000f0300c4c00d
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 8391597217
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33034c30d30cc400f130034f330300c40c30000c0f0303f0c0cc31
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3300c3c300e0f0383033ccc0b30c20f3373002cf00b3cc2
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 21191597217
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30d003c403f1300340cf0000c0f0303ccc0c031
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc30330f0cc30ce0f33730020c0383cce
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 8519597217
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0020c038303330034300d000c0c031003c73002
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 21319597217
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033000fc300ecc008f0020c33803f130034c031000c000f0003c4300d
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 903597217
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333038033c0cc00dc0340f100c3031c3c4c02
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1031597237
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30333003730020c038c031000c0000c0033000f1
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1031597257
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c0cc300e3003730020c33800f100fc400cc000c000f0300c4000d
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1031597277
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc30ce000cc000e0c00b30020c038000d003c403f1000c40030003c000cc300c4c00d
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1031597337
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c0cc03330cccccccc00cf0000c003300ccc000cc
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334c00d33034c30d033c4ccf130cc400f1303c403f1
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3b300e0f03b3c0ecc30b3cc2cc00b3c02ccc08300e
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333cf0cc03330cccf30330c3383cce0c0cc3c33
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1031597357
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33034030d003c403f130034cc3100cc400cc000c000f0300c4c331
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc330f0cc3c0e0c33830330c30b30c2cc00b3c02ccc08300e
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1031597377
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034cc0d003c403f1300340c31330c400cc000c000f0300c4c331
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc3c330f03830ce000cf3302cc3080302cc00b3c020cc08300e
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1031597397
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c3400f100fc4c00d300c4cc31000c00cf000330c331
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3300ccc30ce0f3383033cf308300ecf00b3302cc3083c0e
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1031597477
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cf30020c03800f1000c000fc300c4c00d
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1031597537
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33330cf383033cc008c0cd33334300e03fc4c031003c400fc000c003f0033f0c00d
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1031597557
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf30020c03830ce003c403f1000c000fc300c4c00d
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1031597577
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330340f0d003c403f130034cc3103cc400fc000c000f0300c4cf31
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc3c330f03830ce0c0cc33c2ccf0b3f02cc00b3c0200f08300e
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1031597597
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333340ff130034c0cd033f0c031000c00ff0003f000f1
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c0cc33330fccc33ce33f3730020c0383fce
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1095597217
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334c00d00334c0cd303c40cf1000c0c031003c4ccf1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc33330cc3b330ecc008300ecc0383033
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1159597217
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc34c30d300340c0d33034c331003c4cc31000c0c03100cc4000d
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc3c330033800330c0cf30c20c03800c2cf00b33020c3083c0e
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 8903597217
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc008300e03334ccf130034cccd303c4c031003c43330000c00330cccc00cf1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c03f303fccc0cfccccc03330cccc30330cc3b330ecc0cc0cf3
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 21703597217
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff0cccc00ff0cf3b30020c0383033303340ff130034c031000c003f0003c4cccd
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 7687613397
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00fcc00800fd303f4300e003c7300c300c73030000c030300c030c03d
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 20487613397
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccc300c730cccc03030cc0f3300cf00f3c030f0000c33030cc3c33cf0
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc3cce0c03830ce300fc03fd30ff4c33d00fc4c03d303f73002
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 7687613597
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cccf0c031003c73330cc0f00330000c330300ccc0333c
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf0cc3b330e3033f30020c0380cfd300f4c0fd333f7300e
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 20487613597
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c43ffc0cff333fccfff03ff0cc0f033f0000c3303003fc330fc
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffcc0ff0cf383fce30ffccffdcc008c3fd300f4c0fd03ff4300e
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 391637297
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300fc0e000cc0200f703d3038cf103c70f1c030030c0c000cc0c7cf1
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 391637397
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003cc00f30020c0380003300c400f1000c0000c30030c03d
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 391637557
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038c03300803dc0f4c0e33c40f1c3c703c00c003cc0c7cf1
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 391637577
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d00f703d03c73313cc70f1c0c733c3cf303c00c003c0cf0331
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc33c0ccc3c338f0e0338c03f30b0c23308f023cf4c020308c0e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 391637597
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf1300f400f1303c40cf100cf0c33c000c00330300f0c031
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f30c30330c3cc3ccc3b30030c03b300e0cc3830c3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1031637377
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0cc33330cc0b300200c08300e300f40c31003c40ccc000c0c0cc300c40c3d
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1031637397
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf4cf3d003c403f1300f4c3cc33f30c0cc000c00cf003330c031
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcc3f33cc3cf3cf3cc0cc03330c03830ce0f3383333
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1031637557
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccccef338c02ffc403dc0f4c0e
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1031637577
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcf30330cfcc3fc20cf080fc20c0380f3d003c4c03d300c40030303f00ffc03cc73002
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 7653217
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d300c400f103fc40ff0000c030f00cfc03ff0
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff38300e0cf38cffd00ff4c3fd03ff73002
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 71677237
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c700c00c000cc0c403d
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 71677257
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3303b03d30080c3c3c703103c700c00c000c00c403d
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 71677277
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3300b03d0008c0ec3c703103c700c00c000c00c403d
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 71677297
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3000cc0230380c300f40f1c3c700c00c000cc0c703d
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 71677337
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f133330c0cc03330c031300303330cccc33030000c0303000cc000cc
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c300f0c33c30c30c330eccc3b30c30c038ccfdcc008c0fd300f400fd033f7300e
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 71677377
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c30c3cc00800020c008300e000f4c031003c4c00c000c0000c000c4c03d
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 71677397
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70f133c7cf1c03303100c303000300f1
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3c00cc03303bc0e000fc03
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 71677477
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c703c00c003cc0c403d
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
