import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c5415M : Machine 4 := unpackMachine4 16897823497
noncomputable def c5415tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca06ada8e166cc6baa3859b31cea8e166cc000e000da50003d95069400000000601a938000180724e0000600eda8e166cc
noncomputable def c5415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9c385a6e40038e165353b5c385a6e6ad70e169b901da01c2c95ae70070b253b52000e075ce4800381d00010b2a075ce70070b25
noncomputable def c5415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93651585) c5415tll c5415tlr
noncomputable def c5415trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9d0b4eae9d56c2d3aba3b5d0b4eaeaad742d3aba0000a814e08076c2d3aba3b520000e09ce4800038200000194e09b56c2d3aba
noncomputable def c5415trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9c01c1d6c076c2ca7436d5a01c1d6dd56807075b3b5c3859caead7000374301da000123dae7000048f739c000123dce70003743
noncomputable def c5415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986224011962) c5415trl c5415trr
noncomputable def c5415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986168711609) c5415tl c5415tr
noncomputable def c5415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x70b595000e10b280018000), (unpackWindows 15 3 5 0xe755aead5b53b6ae739ae755ae3b5ceab5b5680ed739276a40038000), c5415t⟩
theorem c5415tll_closed : every (GhostNGram.checkLocal c5415M c5415S 2) c5415tll.values = true := by
  decide +kernel
theorem c5415tlr_closed : every (GhostNGram.checkLocal c5415M c5415S 2) c5415tlr.values = true := by
  decide +kernel
theorem c5415tl_closed : every (GhostNGram.checkLocal c5415M c5415S 2) c5415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93651585) c5415tll c5415tlr (by decide +kernel) c5415tll_closed c5415tlr_closed
theorem c5415trl_closed : every (GhostNGram.checkLocal c5415M c5415S 2) c5415trl.values = true := by
  decide +kernel
theorem c5415trr_closed : every (GhostNGram.checkLocal c5415M c5415S 2) c5415trr.values = true := by
  decide +kernel
theorem c5415tr_closed : every (GhostNGram.checkLocal c5415M c5415S 2) c5415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986224011962) c5415trl c5415trr (by decide +kernel) c5415trl_closed c5415trr_closed
theorem c5415t_closed : every (GhostNGram.checkLocal c5415M c5415S 2) c5415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986168711609) c5415tl c5415tr (by decide +kernel) c5415tl_closed c5415tr_closed
noncomputable def c5415 : VerifiedNonhalting4 := ⟨c5415M,
  GhostNGram.check_neverHalts c5415M c5415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5415t_closed)⟩
noncomputable def c5416M : Machine 4 := unpackMachine4 17025823497
noncomputable def c5416tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef4800391d000f66416f0000000328100016648a04003d99279400000000601e938000180000e000de50003d9945ac
noncomputable def c5416tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x75cacca5301de000123c075cacca4301df2b3212c000006538201de01cac940038e5663d3bd20000e080003245382
noncomputable def c5416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78432541) c5416tl c5416tr
noncomputable def c5416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x72b599200e52b300018000), (unpackWindows 4 3 5 0x1de77a40038000), c5416t⟩
theorem c5416tl_closed : every (GhostNGram.checkLocal c5416M c5416S 2) c5416tl.values = true := by
  decide +kernel
theorem c5416tr_closed : every (GhostNGram.checkLocal c5416M c5416S 2) c5416tr.values = true := by
  decide +kernel
theorem c5416t_closed : every (GhostNGram.checkLocal c5416M c5416S 2) c5416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78432541) c5416tl c5416tr (by decide +kernel) c5416tl_closed c5416tr_closed
noncomputable def c5416 : VerifiedNonhalting4 := ⟨c5416M,
  GhostNGram.check_neverHalts c5416M c5416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5416t_closed)⟩
noncomputable def c5417M : Machine 4 := unpackMachine4 17089823497
noncomputable def c5417tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa72a074000395028100012540a04ed4800381d000ee541a50003c95069400000000601a938000180000e000da500000003281
noncomputable def c5417tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db0929d0c0002a0538201da000123c076a9ca743000e38494d4ed4800038201da01c2494003b94e535000f25394d40000065382
noncomputable def c5417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69511197) c5417tl c5417tr
noncomputable def c5417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x709495072a001c24a7394e8494a7280018000), (unpackWindows 4 3 5 0x1da76a40038000), c5417t⟩
theorem c5417tl_closed : every (GhostNGram.checkLocal c5417M c5417S 2) c5417tl.values = true := by
  decide +kernel
theorem c5417tr_closed : every (GhostNGram.checkLocal c5417M c5417S 2) c5417tr.values = true := by
  decide +kernel
theorem c5417t_closed : every (GhostNGram.checkLocal c5417M c5417S 2) c5417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69511197) c5417tl c5417tr (by decide +kernel) c5417tl_closed c5417tr_closed
noncomputable def c5417 : VerifiedNonhalting4 := ⟨c5417M,
  GhostNGram.check_neverHalts c5417M c5417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5417t_closed)⟩
noncomputable def c5418M : Machine 4 := unpackMachine4 17217823497
noncomputable def c5418tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xedbd2348e03b6e3a622a0edbc6988a83b6e01d2380003e15479400000000601e938000180000e000de50003d314794
noncomputable def c5418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf48d30d40004698a1d01de01d3094ef48003a1d0000000ca04000615428100014c50a04000530aa1d
noncomputable def c5418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021097232608) c5418tll c5418tlr
noncomputable def c5418trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18a14e0800000653820000aa14e08076d311a5d000e3a614f40768e91a5d01db1a46974ef48000382
noncomputable def c5418trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1df1a6254c077d30a95301de3a6254c003e1526bf01da3a62f28076c698bca01de000123c003d3126bf
noncomputable def c5418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31896677322) c5418trl c5418trr
noncomputable def c5418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042500661) c5418tl c5418tr
noncomputable def c5418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46981d314c5311a5234c2a801d2988c6911d234c280018000), (unpackWindows 5 3 5 0xef01da77a40038000), c5418t⟩
theorem c5418tll_closed : every (GhostNGram.checkLocal c5418M c5418S 2) c5418tll.values = true := by
  decide +kernel
theorem c5418tlr_closed : every (GhostNGram.checkLocal c5418M c5418S 2) c5418tlr.values = true := by
  decide +kernel
theorem c5418tl_closed : every (GhostNGram.checkLocal c5418M c5418S 2) c5418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021097232608) c5418tll c5418tlr (by decide +kernel) c5418tll_closed c5418tlr_closed
theorem c5418trl_closed : every (GhostNGram.checkLocal c5418M c5418S 2) c5418trl.values = true := by
  decide +kernel
theorem c5418trr_closed : every (GhostNGram.checkLocal c5418M c5418S 2) c5418trr.values = true := by
  decide +kernel
theorem c5418tr_closed : every (GhostNGram.checkLocal c5418M c5418S 2) c5418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31896677322) c5418trl c5418trr (by decide +kernel) c5418trl_closed c5418trr_closed
theorem c5418t_closed : every (GhostNGram.checkLocal c5418M c5418S 2) c5418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042500661) c5418tl c5418tr (by decide +kernel) c5418tl_closed c5418tr_closed
noncomputable def c5418 : VerifiedNonhalting4 := ⟨c5418M,
  GhostNGram.check_neverHalts c5418M c5418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5418t_closed)⟩
noncomputable def c5419M : Machine 4 := unpackMachine4 17345823497
noncomputable def c5419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed4800391d0000fa2a47400051522813b623959ea0000000328100016548a04003d9526943b6347d1ea0003800369400000000601a938000180000f4549a50ed8d9f47a8
noncomputable def c5419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1dafa2a32c076caca8cb00000194e080002a4538201da000123c076be8fa4501db2b3e914003d9f453501da01cac94003d1f4535000e39594d4ed48000382
noncomputable def c5419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78424349) c5419tl c5419tr
noncomputable def c5419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1cad67d28fa5952a2a401ca567be8f9594fa280018000), (unpackWindows 4 3 5 0x1da76a40038000), c5419t⟩
theorem c5419tl_closed : every (GhostNGram.checkLocal c5419M c5419S 2) c5419tl.values = true := by
  decide +kernel
theorem c5419tr_closed : every (GhostNGram.checkLocal c5419M c5419S 2) c5419tr.values = true := by
  decide +kernel
theorem c5419t_closed : every (GhostNGram.checkLocal c5419M c5419S 2) c5419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78424349) c5419tl c5419tr (by decide +kernel) c5419tl_closed c5419tr_closed
noncomputable def c5419 : VerifiedNonhalting4 := ⟨c5419M,
  GhostNGram.check_neverHalts c5419M c5419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5419t_closed)⟩
noncomputable def c5420M : Machine 4 := unpackMachine4 17473823497
noncomputable def c5420tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x52caa1d00014c2a87400061542810000000ca0400059542813b52000e874003e1546946ce347d1f60003800369400000000601a938000180000f6551a51b3880747e0
noncomputable def c5420tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76d2ca9d301db4c2a74ced98e988aa0000aa14e08ed9be968aa01da000123c076d1f4b4d3b520000e08ed98e8fa45000efa594d40038e985353b66fa3e9140000065382
noncomputable def c5420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810079781) c5420tl c5420tr
noncomputable def c5420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1d30fa5a8fa6154b2a801d1f478e8fa6154b280018000), (unpackWindows 5 3 5 0x1db301da76a40038000), c5420t⟩
theorem c5420tl_closed : every (GhostNGram.checkLocal c5420M c5420S 2) c5420tl.values = true := by
  decide +kernel
theorem c5420tr_closed : every (GhostNGram.checkLocal c5420M c5420S 2) c5420tr.values = true := by
  decide +kernel
theorem c5420t_closed : every (GhostNGram.checkLocal c5420M c5420S 2) c5420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810079781) c5420tl c5420tr (by decide +kernel) c5420tl_closed c5420tr_closed
noncomputable def c5420 : VerifiedNonhalting4 := ⟨c5420M,
  GhostNGram.check_neverHalts c5420M c5420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5420t_closed)⟩
noncomputable def c5421M : Machine 4 := unpackMachine4 17537823497
noncomputable def c5421tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4a4a81d00010a2a074ed4800381d00012540a0400051502817bd2000e074003c950694000f4541a51e93800018000000000601a938000180000e000da500000003281
noncomputable def c5421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af7d25293d7bdf494a4f4076d25293d6bdf294a4f5ef7ca5293d3b5f494a4f40038e1453501db294a4f4003ca525356bde01c2895ef78070a25000f49494d4ed7ca5293d
noncomputable def c5421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810062885) c5421tll c5421tlr
noncomputable def c5421trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef7800048f3b5f2949eac0002a053827bd20000e08000006538201da000123daf78e1493d7bde38524f5ef7c29293d3b5f0a4a4f5af7c29293d3b5e38524f4ed48000382
noncomputable def c5421trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af780707d37bde01c1f4def7c2927cb7bdf4949f2daf7c2927cb7bde3851f2daf7ca527cb7bdf2949f2c076ca4a7c33b5e3851eadef780037c301db0a29f0daf7d2527cb
noncomputable def c5421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020006836139) c5421trl c5421trr
noncomputable def c5421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31879407933) c5421tl c5421tr
noncomputable def c5421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3852149525294a545424a80070851529280018000), (unpackWindows 8 3 5 0x7bded7bced780ed7bd276a40038000), c5421t⟩
theorem c5421tll_closed : every (GhostNGram.checkLocal c5421M c5421S 2) c5421tll.values = true := by
  decide +kernel
theorem c5421tlr_closed : every (GhostNGram.checkLocal c5421M c5421S 2) c5421tlr.values = true := by
  decide +kernel
theorem c5421tl_closed : every (GhostNGram.checkLocal c5421M c5421S 2) c5421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810062885) c5421tll c5421tlr (by decide +kernel) c5421tll_closed c5421tlr_closed
theorem c5421trl_closed : every (GhostNGram.checkLocal c5421M c5421S 2) c5421trl.values = true := by
  decide +kernel
theorem c5421trr_closed : every (GhostNGram.checkLocal c5421M c5421S 2) c5421trr.values = true := by
  decide +kernel
theorem c5421tr_closed : every (GhostNGram.checkLocal c5421M c5421S 2) c5421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020006836139) c5421trl c5421trr (by decide +kernel) c5421trl_closed c5421trr_closed
theorem c5421t_closed : every (GhostNGram.checkLocal c5421M c5421S 2) c5421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31879407933) c5421tl c5421tr (by decide +kernel) c5421tl_closed c5421tr_closed
noncomputable def c5421 : VerifiedNonhalting4 := ⟨c5421M,
  GhostNGram.check_neverHalts c5421M c5421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5421t_closed)⟩
noncomputable def c5422M : Machine 4 := unpackMachine4 17665823497
noncomputable def c5422tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16d32c740778076d250000000ca0400069962813bd2000ec74003e9955bc5e6601da3a0003800379400000000601e938000180000fa659e51799da368e8
noncomputable def c5422tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d76d3335c077db4cadb3af23b6a6c8ebcc6da9b201de000123cef4800038200000194e08ebcc6d1b4d000e3b698f4ebc8ed1b4d01d768db59400032c5382
noncomputable def c5422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013818925) c5422tl c5422tr
noncomputable def c5422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x236d0edab46da65803b46d11da36d300018000), (unpackWindows 6 3 5 0xebc80ef01d677a40038000), c5422t⟩
theorem c5422tl_closed : every (GhostNGram.checkLocal c5422M c5422S 2) c5422tl.values = true := by
  decide +kernel
theorem c5422tr_closed : every (GhostNGram.checkLocal c5422M c5422S 2) c5422tr.values = true := by
  decide +kernel
theorem c5422t_closed : every (GhostNGram.checkLocal c5422M c5422S 2) c5422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013818925) c5422tl c5422tr (by decide +kernel) c5422tl_closed c5422tr_closed
noncomputable def c5422 : VerifiedNonhalting4 := ⟨c5422M,
  GhostNGram.check_neverHalts c5422M c5422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5422t_closed)⟩
noncomputable def c5423M : Machine 4 := unpackMachine4 17729823497
noncomputable def c5423tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa7aa0740003d5028100012540a04ed4800381d000ef541a50003c95069400000000601a938000180000e000da500000003281
noncomputable def c5423tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db0929f0c0002a0538201da000123c076a9ea7c3000e38494d4ed4800038201da01c2494003bd4f535000f253d4d40000065382
noncomputable def c5423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69511197) c5423tl c5423tr
noncomputable def c5423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70949507aa001c24a7bd4f8494a7a80018000), (unpackWindows 4 3 5 0x1da76a40038000), c5423t⟩
theorem c5423tl_closed : every (GhostNGram.checkLocal c5423M c5423S 2) c5423tl.values = true := by
  decide +kernel
theorem c5423tr_closed : every (GhostNGram.checkLocal c5423M c5423S 2) c5423tr.values = true := by
  decide +kernel
theorem c5423t_closed : every (GhostNGram.checkLocal c5423M c5423S 2) c5423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69511197) c5423tl c5423tr (by decide +kernel) c5423tl_closed c5423tr_closed
noncomputable def c5423 : VerifiedNonhalting4 := ⟨c5423M,
  GhostNGram.check_neverHalts c5423M c5423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5423t_closed)⟩
noncomputable def c5424M : Machine 4 := unpackMachine4 16645031497
noncomputable def c5424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff0c3fc0c3f330fc00ff3c0f0303f3f030000c3c030303c3c0fc
noncomputable def c5424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cbf032fcfc4f0cdfc33433f1ccfc4f0f1003c700f1fc3c4f3f1
noncomputable def c5424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c5424tll c5424tlr
noncomputable def c5424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3bf3cefcc3833ceccf38330eccc3bc3f2c0fc8c3f23c038f30e
noncomputable def c5424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffcc3ffffcecc0fcf03f0ff3b3fcec3f38cfcef3f38ffce
noncomputable def c5424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c5424trl c5424trr
noncomputable def c5424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c5424tl c5424tr
noncomputable def c5424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5424t⟩
theorem c5424tll_closed : every (GhostNGram.checkLocal c5424M c5424S 2) c5424tll.values = true := by
  decide +kernel
theorem c5424tlr_closed : every (GhostNGram.checkLocal c5424M c5424S 2) c5424tlr.values = true := by
  decide +kernel
theorem c5424tl_closed : every (GhostNGram.checkLocal c5424M c5424S 2) c5424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c5424tll c5424tlr (by decide +kernel) c5424tll_closed c5424tlr_closed
theorem c5424trl_closed : every (GhostNGram.checkLocal c5424M c5424S 2) c5424trl.values = true := by
  decide +kernel
theorem c5424trr_closed : every (GhostNGram.checkLocal c5424M c5424S 2) c5424trr.values = true := by
  decide +kernel
theorem c5424tr_closed : every (GhostNGram.checkLocal c5424M c5424S 2) c5424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c5424trl c5424trr (by decide +kernel) c5424trl_closed c5424trr_closed
theorem c5424t_closed : every (GhostNGram.checkLocal c5424M c5424S 2) c5424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c5424tl c5424tr (by decide +kernel) c5424tl_closed c5424tr_closed
noncomputable def c5424 : VerifiedNonhalting4 := ⟨c5424M,
  GhostNGram.check_neverHalts c5424M c5424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5424t_closed)⟩
noncomputable def c5425M : Machine 4 := unpackMachine4 16648231497
noncomputable def c5425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcf0efc3bff20fc8ff20c3bccdc3c4ccdf3f0030f0c0cfc03c7c32
noncomputable def c5425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5425t⟩
theorem c5425t_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425t.values = true := by
  decide +kernel
noncomputable def c5425 : VerifiedNonhalting4 := ⟨c5425M,
  GhostNGram.check_neverHalts c5425M c5425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5425t_closed)⟩
noncomputable def c5426M : Machine 4 := unpackMachine4 16667431497
noncomputable def c5426tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf7be07400055ef81d000f0b2ab2000000032813b52000e074003d5ef7c0000eaabdf00003800369400000000601a938000180000ef7bdf00003d9557c0
noncomputable def c5426tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e1653601da000123c000595238200010b2a4780768070b260000f7c0e0800055f038200016556074ed4800038200000194e080002ab0382
noncomputable def c5426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44759069) c5426tl c5426tr
noncomputable def c5426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe16b2aa01c1557d5ef7bdf0b280018000), (unpackWindows 4 3 5 0x1da76a40038000), c5426t⟩
theorem c5426tl_closed : every (GhostNGram.checkLocal c5426M c5426S 2) c5426tl.values = true := by
  decide +kernel
theorem c5426tr_closed : every (GhostNGram.checkLocal c5426M c5426S 2) c5426tr.values = true := by
  decide +kernel
theorem c5426t_closed : every (GhostNGram.checkLocal c5426M c5426S 2) c5426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44759069) c5426tl c5426tr (by decide +kernel) c5426tl_closed c5426tr_closed
noncomputable def c5426 : VerifiedNonhalting4 := ⟨c5426M,
  GhostNGram.check_neverHalts c5426M c5426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5426t_closed)⟩
noncomputable def c5427M : Machine 4 := unpackMachine4 16677031497
noncomputable def c5427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf37f0cd0cf3400f1fffc030fc3c3343ff03cfc3f3f0fc3c00030fc0c0f0f00cfc0fff0
noncomputable def c5427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f3fcfbff3e03cf8f33efccf83f3e00fcbf03203cc8ffcd03f343fcdfff34333e
noncomputable def c5427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c5427tl c5427tr
noncomputable def c5427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5427t⟩
theorem c5427tl_closed : every (GhostNGram.checkLocal c5427M c5427S 2) c5427tl.values = true := by
  decide +kernel
theorem c5427tr_closed : every (GhostNGram.checkLocal c5427M c5427S 2) c5427tr.values = true := by
  decide +kernel
theorem c5427t_closed : every (GhostNGram.checkLocal c5427M c5427S 2) c5427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c5427tl c5427tr (by decide +kernel) c5427tl_closed c5427tr_closed
noncomputable def c5427 : VerifiedNonhalting4 := ⟨c5427M,
  GhostNGram.check_neverHalts c5427M c5427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5427t_closed)⟩
noncomputable def c5428M : Machine 4 := unpackMachine4 16680231497
noncomputable def c5428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c3c3033f0cf1
noncomputable def c5428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbf3e0fc833e3cf83fe
noncomputable def c5428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5428tl c5428tr
noncomputable def c5428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5428t⟩
theorem c5428tl_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428tl.values = true := by
  decide +kernel
theorem c5428tr_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428tr.values = true := by
  decide +kernel
theorem c5428t_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5428tl c5428tr (by decide +kernel) c5428tl_closed c5428tr_closed
noncomputable def c5428 : VerifiedNonhalting4 := ⟨c5428M,
  GhostNGram.check_neverHalts c5428M c5428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5428t_closed)⟩
noncomputable def c5429M : Machine 4 := unpackMachine4 16699431497
noncomputable def c5429tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x572b89e01da01bb29800065713823b520000e0800000653820000ecae278003d72b9c40000000ca04003800369400000000601a938000180000eecae710ed4800371d
noncomputable def c5429tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79bab9baf01e75ae6ebc076800048f3ceeead6b98f3bd6b5ae601e63766ebc079d6b5cde3cee01bab980798dd5cde000eeae5738003d6b95ce01e6ead7378f3b8dd5ae6
noncomputable def c5429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954045878) c5429tl c5429tr
noncomputable def c5429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ae5d5c8dd9ad6aead46ea806eae56ecac0018000), (unpackWindows 5 3 5 0xf301da76a40038000), c5429t⟩
theorem c5429tl_closed : every (GhostNGram.checkLocal c5429M c5429S 2) c5429tl.values = true := by
  decide +kernel
theorem c5429tr_closed : every (GhostNGram.checkLocal c5429M c5429S 2) c5429tr.values = true := by
  decide +kernel
theorem c5429t_closed : every (GhostNGram.checkLocal c5429M c5429S 2) c5429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954045878) c5429tl c5429tr (by decide +kernel) c5429tl_closed c5429tr_closed
noncomputable def c5429 : VerifiedNonhalting4 := ⟨c5429M,
  GhostNGram.check_neverHalts c5429M c5429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5429t_closed)⟩
noncomputable def c5430M : Machine 4 := unpackMachine4 16702631497
noncomputable def c5430t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3fc3cff3f3fcf03f3ccfbf33e033fc03f2fc337f032003c40030fc0c030fc3c334333e
noncomputable def c5430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c5430t⟩
theorem c5430t_closed : every (GhostNGram.checkLocal c5430M c5430S 2) c5430t.values = true := by
  decide +kernel
noncomputable def c5430 : VerifiedNonhalting4 := ⟨c5430M,
  GhostNGram.check_neverHalts c5430M c5430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5430t_closed)⟩
noncomputable def c5431M : Machine 4 := unpackMachine4 16769839497
noncomputable def c5431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334cfc00c3c30f0f3031
noncomputable def c5431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc0333cbcf20fcbc3f
noncomputable def c5431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5431tl c5431tr
noncomputable def c5431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5431t⟩
theorem c5431tl_closed : every (GhostNGram.checkLocal c5431M c5431S 1) c5431tl.values = true := by
  decide +kernel
theorem c5431tr_closed : every (GhostNGram.checkLocal c5431M c5431S 1) c5431tr.values = true := by
  decide +kernel
theorem c5431t_closed : every (GhostNGram.checkLocal c5431M c5431S 1) c5431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5431tl c5431tr (by decide +kernel) c5431tl_closed c5431tr_closed
noncomputable def c5431 : VerifiedNonhalting4 := ⟨c5431M,
  GhostNGram.check_neverHalts c5431M c5431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5431t_closed)⟩
noncomputable def c5432M : Machine 4 := unpackMachine4 16833839497
noncomputable def c5432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cb032f0c8ccd03370cdf3340f133f3cfc30f003030c3c30f0f30f1
noncomputable def c5432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3f3c0ff030cfc303ffcbc03cfc8cf2f3c83f23fcb303
noncomputable def c5432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5432tl c5432tr
noncomputable def c5432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5432t⟩
theorem c5432tl_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432tl.values = true := by
  decide +kernel
theorem c5432tr_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432tr.values = true := by
  decide +kernel
theorem c5432t_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5432tl c5432tr (by decide +kernel) c5432tl_closed c5432tr_closed
noncomputable def c5432 : VerifiedNonhalting4 := ⟨c5432M,
  GhostNGram.check_neverHalts c5432M c5432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5432t_closed)⟩
noncomputable def c5433M : Machine 4 := unpackMachine4 16897839497
noncomputable def c5433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf23337ccdf0cbcfc03c7c3c00c3c3033f30f1
noncomputable def c5433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f000f003cfc8ff2ffcbc03
noncomputable def c5433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5433tl c5433tr
noncomputable def c5433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5433t⟩
theorem c5433tl_closed : every (GhostNGram.checkLocal c5433M c5433S 1) c5433tl.values = true := by
  decide +kernel
theorem c5433tr_closed : every (GhostNGram.checkLocal c5433M c5433S 1) c5433tr.values = true := by
  decide +kernel
theorem c5433t_closed : every (GhostNGram.checkLocal c5433M c5433S 1) c5433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5433tl c5433tr (by decide +kernel) c5433tl_closed c5433tr_closed
noncomputable def c5433 : VerifiedNonhalting4 := ⟨c5433M,
  GhostNGram.check_neverHalts c5433M c5433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5433t_closed)⟩
noncomputable def c5434M : Machine 4 := unpackMachine4 17025839497
noncomputable def c5434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13337c3c00c3c3030f0cfc
noncomputable def c5434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc0333cbcf20fcbc3f
noncomputable def c5434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5434tl c5434tr
noncomputable def c5434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5434t⟩
theorem c5434tl_closed : every (GhostNGram.checkLocal c5434M c5434S 1) c5434tl.values = true := by
  decide +kernel
theorem c5434tr_closed : every (GhostNGram.checkLocal c5434M c5434S 1) c5434tr.values = true := by
  decide +kernel
theorem c5434t_closed : every (GhostNGram.checkLocal c5434M c5434S 1) c5434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5434tl c5434tr (by decide +kernel) c5434tl_closed c5434tr_closed
noncomputable def c5434 : VerifiedNonhalting4 := ⟨c5434M,
  GhostNGram.check_neverHalts c5434M c5434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5434t_closed)⟩
noncomputable def c5435M : Machine 4 := unpackMachine4 17089839497
noncomputable def c5435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc0d3337ccd33f00f100c3c30f0f0c0d
noncomputable def c5435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff00c03f33cbcf20fc8c3f
noncomputable def c5435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5435tl c5435tr
noncomputable def c5435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5435t⟩
theorem c5435tl_closed : every (GhostNGram.checkLocal c5435M c5435S 1) c5435tl.values = true := by
  decide +kernel
theorem c5435tr_closed : every (GhostNGram.checkLocal c5435M c5435S 1) c5435tr.values = true := by
  decide +kernel
theorem c5435t_closed : every (GhostNGram.checkLocal c5435M c5435S 1) c5435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5435tl c5435tr (by decide +kernel) c5435tl_closed c5435tr_closed
noncomputable def c5435 : VerifiedNonhalting4 := ⟨c5435M,
  GhostNGram.check_neverHalts c5435M c5435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5435t_closed)⟩
noncomputable def c5436M : Machine 4 := unpackMachine4 17217839497
noncomputable def c5436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf334cfc00c3c30f0f00f1
noncomputable def c5436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3c83f2f00fc3f
noncomputable def c5436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5436tl c5436tr
noncomputable def c5436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5436t⟩
theorem c5436tl_closed : every (GhostNGram.checkLocal c5436M c5436S 1) c5436tl.values = true := by
  decide +kernel
theorem c5436tr_closed : every (GhostNGram.checkLocal c5436M c5436S 1) c5436tr.values = true := by
  decide +kernel
theorem c5436t_closed : every (GhostNGram.checkLocal c5436M c5436S 1) c5436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5436tl c5436tr (by decide +kernel) c5436tl_closed c5436tr_closed
noncomputable def c5436 : VerifiedNonhalting4 := ⟨c5436M,
  GhostNGram.check_neverHalts c5436M c5436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5436t_closed)⟩
noncomputable def c5437M : Machine 4 := unpackMachine4 17345839497
noncomputable def c5437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc33f3c83f2f0ffc323337ccd33f0030f0c3c3c03c4cf2
noncomputable def c5437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5437t⟩
theorem c5437t_closed : every (GhostNGram.checkLocal c5437M c5437S 1) c5437t.values = true := by
  decide +kernel
noncomputable def c5437 : VerifiedNonhalting4 := ⟨c5437M,
  GhostNGram.check_neverHalts c5437M c5437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5437t_closed)⟩
noncomputable def c5438M : Machine 4 := unpackMachine4 17473839497
noncomputable def c5438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc33f3c83f2f0ffc323337ccd33f0030f0c3c3c03c4cf2
noncomputable def c5438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5438t⟩
theorem c5438t_closed : every (GhostNGram.checkLocal c5438M c5438S 1) c5438t.values = true := by
  decide +kernel
noncomputable def c5438 : VerifiedNonhalting4 := ⟨c5438M,
  GhostNGram.check_neverHalts c5438M c5438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5438t_closed)⟩
noncomputable def c5439M : Machine 4 := unpackMachine4 17537839497
noncomputable def c5439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc33f3c83f2f0ffc323337ccd33f0030f0c3c3c03c4cf2
noncomputable def c5439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5439t⟩
theorem c5439t_closed : every (GhostNGram.checkLocal c5439M c5439S 1) c5439t.values = true := by
  decide +kernel
noncomputable def c5439 : VerifiedNonhalting4 := ⟨c5439M,
  GhostNGram.check_neverHalts c5439M c5439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5439t_closed)⟩
noncomputable def c5440M : Machine 4 := unpackMachine4 17665839497
noncomputable def c5440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334cfc00c3c30f0f3cfc
noncomputable def c5440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc3333cbcf20fcbc3f
noncomputable def c5440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5440tl c5440tr
noncomputable def c5440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5440t⟩
theorem c5440tl_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440tl.values = true := by
  decide +kernel
theorem c5440tr_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440tr.values = true := by
  decide +kernel
theorem c5440t_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5440tl c5440tr (by decide +kernel) c5440tl_closed c5440tr_closed
noncomputable def c5440 : VerifiedNonhalting4 := ⟨c5440M,
  GhostNGram.check_neverHalts c5440M c5440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5440t_closed)⟩
noncomputable def c5441M : Machine 4 := unpackMachine4 17729839497
noncomputable def c5441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc33f3c83f2f0ffc323337ccd33f0030f0c3c3c03c4cf2
noncomputable def c5441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5441t⟩
theorem c5441t_closed : every (GhostNGram.checkLocal c5441M c5441S 1) c5441t.values = true := by
  decide +kernel
noncomputable def c5441 : VerifiedNonhalting4 := ⟨c5441M,
  GhostNGram.check_neverHalts c5441M c5441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5441t_closed)⟩
noncomputable def c5442M : Machine 4 := unpackMachine4 16769855497
noncomputable def c5442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc3ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c5442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5442t⟩
theorem c5442t_closed : every (GhostNGram.checkLocal c5442M c5442S 1) c5442t.values = true := by
  decide +kernel
noncomputable def c5442 : VerifiedNonhalting4 := ⟨c5442M,
  GhostNGram.check_neverHalts c5442M c5442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5442t_closed)⟩
noncomputable def c5443M : Machine 4 := unpackMachine4 16833855497
noncomputable def c5443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c5443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcff2ffcbc03f0c83f233f7cfdc0cb3f2
noncomputable def c5443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5443tl c5443tr
noncomputable def c5443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5443t⟩
theorem c5443tl_closed : every (GhostNGram.checkLocal c5443M c5443S 1) c5443tl.values = true := by
  decide +kernel
theorem c5443tr_closed : every (GhostNGram.checkLocal c5443M c5443S 1) c5443tr.values = true := by
  decide +kernel
theorem c5443t_closed : every (GhostNGram.checkLocal c5443M c5443S 1) c5443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5443tl c5443tr (by decide +kernel) c5443tl_closed c5443tr_closed
noncomputable def c5443 : VerifiedNonhalting4 := ⟨c5443M,
  GhostNGram.check_neverHalts c5443M c5443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5443t_closed)⟩
noncomputable def c5444M : Machine 4 := unpackMachine4 16897855497
noncomputable def c5444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4cfc00c3c30f0f3cfc
noncomputable def c5444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003f00fff20fcb3f23fc8003
noncomputable def c5444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5444tl c5444tr
noncomputable def c5444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5444t⟩
theorem c5444tl_closed : every (GhostNGram.checkLocal c5444M c5444S 1) c5444tl.values = true := by
  decide +kernel
theorem c5444tr_closed : every (GhostNGram.checkLocal c5444M c5444S 1) c5444tr.values = true := by
  decide +kernel
theorem c5444t_closed : every (GhostNGram.checkLocal c5444M c5444S 1) c5444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5444tl c5444tr (by decide +kernel) c5444tl_closed c5444tr_closed
noncomputable def c5444 : VerifiedNonhalting4 := ⟨c5444M,
  GhostNGram.check_neverHalts c5444M c5444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5444t_closed)⟩
noncomputable def c5445M : Machine 4 := unpackMachine4 17025855497
noncomputable def c5445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3ff3f7c320fc8cfc03c4c3c00c3c30f0f0cfd
noncomputable def c5445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5445t⟩
theorem c5445t_closed : every (GhostNGram.checkLocal c5445M c5445S 1) c5445t.values = true := by
  decide +kernel
noncomputable def c5445 : VerifiedNonhalting4 := ⟨c5445M,
  GhostNGram.check_neverHalts c5445M c5445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5445t_closed)⟩
noncomputable def c5446M : Machine 4 := unpackMachine4 17089855497
noncomputable def c5446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0ffc3233f7cfd0fc80f130f7c3c00c3c3033f3c3d
noncomputable def c5446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5446t⟩
theorem c5446t_closed : every (GhostNGram.checkLocal c5446M c5446S 1) c5446t.values = true := by
  decide +kernel
noncomputable def c5446 : VerifiedNonhalting4 := ⟨c5446M,
  GhostNGram.check_neverHalts c5446M c5446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5446t_closed)⟩
noncomputable def c5447M : Machine 4 := unpackMachine4 17217855497
noncomputable def c5447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c83f2f00c0f133f7c3c00c3c3033f3cfd
noncomputable def c5447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5447t⟩
theorem c5447t_closed : every (GhostNGram.checkLocal c5447M c5447S 1) c5447t.values = true := by
  decide +kernel
noncomputable def c5447 : VerifiedNonhalting4 := ⟨c5447M,
  GhostNGram.check_neverHalts c5447M c5447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5447t_closed)⟩
noncomputable def c5448M : Machine 4 := unpackMachine4 17345855497
noncomputable def c5448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c5448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5448t⟩
theorem c5448t_closed : every (GhostNGram.checkLocal c5448M c5448S 1) c5448t.values = true := by
  decide +kernel
noncomputable def c5448 : VerifiedNonhalting4 := ⟨c5448M,
  GhostNGram.check_neverHalts c5448M c5448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5448t_closed)⟩
noncomputable def c5449M : Machine 4 := unpackMachine4 17473855497
noncomputable def c5449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c5449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5449t⟩
theorem c5449t_closed : every (GhostNGram.checkLocal c5449M c5449S 1) c5449t.values = true := by
  decide +kernel
noncomputable def c5449 : VerifiedNonhalting4 := ⟨c5449M,
  GhostNGram.check_neverHalts c5449M c5449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5449t_closed)⟩
noncomputable def c5450M : Machine 4 := unpackMachine4 17537855497
noncomputable def c5450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c5450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5450t⟩
theorem c5450t_closed : every (GhostNGram.checkLocal c5450M c5450S 1) c5450t.values = true := by
  decide +kernel
noncomputable def c5450 : VerifiedNonhalting4 := ⟨c5450M,
  GhostNGram.check_neverHalts c5450M c5450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5450t_closed)⟩
noncomputable def c5451M : Machine 4 := unpackMachine4 17665855497
noncomputable def c5451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff3f7c320fcbcfc03c7c3c00c3c3033f0cfd
noncomputable def c5451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5451t⟩
theorem c5451t_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451t.values = true := by
  decide +kernel
noncomputable def c5451 : VerifiedNonhalting4 := ⟨c5451M,
  GhostNGram.check_neverHalts c5451M c5451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5451t_closed)⟩
noncomputable def c5452M : Machine 4 := unpackMachine4 17729855497
noncomputable def c5452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c5452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5452t⟩
theorem c5452t_closed : every (GhostNGram.checkLocal c5452M c5452S 1) c5452t.values = true := by
  decide +kernel
noncomputable def c5452 : VerifiedNonhalting4 := ⟨c5452M,
  GhostNGram.check_neverHalts c5452M c5452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5452t_closed)⟩
noncomputable def c5453M : Machine 4 := unpackMachine4 16648263497
noncomputable def c5453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303df0f40f1c3c403df3f0c3100c3c3033f3c31
noncomputable def c5453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0fc0cec338ccecfc8ff2f3f7c320fcbff2
noncomputable def c5453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5453tl c5453tr
noncomputable def c5453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5453t⟩
theorem c5453tl_closed : every (GhostNGram.checkLocal c5453M c5453S 1) c5453tl.values = true := by
  decide +kernel
theorem c5453tr_closed : every (GhostNGram.checkLocal c5453M c5453S 1) c5453tr.values = true := by
  decide +kernel
theorem c5453t_closed : every (GhostNGram.checkLocal c5453M c5453S 1) c5453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5453tl c5453tr (by decide +kernel) c5453tl_closed c5453tr_closed
noncomputable def c5453 : VerifiedNonhalting4 := ⟨c5453M,
  GhostNGram.check_neverHalts c5453M c5453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5453t_closed)⟩
noncomputable def c5454M : Machine 4 := unpackMachine4 16651463497
noncomputable def c5454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cfcf0c7c3000c0c3033f00f1
noncomputable def c5454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0ffff2c038cce0fcb3f2f3f4032f0c8ff2
noncomputable def c5454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5454tl c5454tr
noncomputable def c5454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5454t⟩
theorem c5454tl_closed : every (GhostNGram.checkLocal c5454M c5454S 1) c5454tl.values = true := by
  decide +kernel
theorem c5454tr_closed : every (GhostNGram.checkLocal c5454M c5454S 1) c5454tr.values = true := by
  decide +kernel
theorem c5454t_closed : every (GhostNGram.checkLocal c5454M c5454S 1) c5454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5454tl c5454tr (by decide +kernel) c5454tl_closed c5454tr_closed
noncomputable def c5454 : VerifiedNonhalting4 := ⟨c5454M,
  GhostNGram.check_neverHalts c5454M c5454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5454t_closed)⟩
noncomputable def c5455M : Machine 4 := unpackMachine4 16654663497
noncomputable def c5455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfdf3f3c3100c3c3033f00f1
noncomputable def c5455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccec0fcff2f0c83f2cfcbff2
noncomputable def c5455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5455tl c5455tr
noncomputable def c5455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5455t⟩
theorem c5455tl_closed : every (GhostNGram.checkLocal c5455M c5455S 1) c5455tl.values = true := by
  decide +kernel
theorem c5455tr_closed : every (GhostNGram.checkLocal c5455M c5455S 1) c5455tr.values = true := by
  decide +kernel
theorem c5455t_closed : every (GhostNGram.checkLocal c5455M c5455S 1) c5455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5455tl c5455tr (by decide +kernel) c5455tl_closed c5455tr_closed
noncomputable def c5455 : VerifiedNonhalting4 := ⟨c5455M,
  GhostNGram.check_neverHalts c5455M c5455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5455t_closed)⟩
noncomputable def c5456M : Machine 4 := unpackMachine4 16667463497
noncomputable def c5456tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04003c34cbd05cd20000a04003e730bc000000000601eb38000180000e000de50003eb30bc0
noncomputable def c5456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x270d31374134eb39cc104d30d67304134c21acb13bd6000e674000699799d0001985e674134e739cc1
noncomputable def c5456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111379080333) c5456tll c5456tlr
noncomputable def c5456tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1de000163c000673084e0001acc2138003c21a63e00270d660980779610d2e3bd602c2138009e73982600010d32879eb9800582600019840e08009eb304dd3bd60000e0800000653820001a650e08009eb39826
noncomputable def c5456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658338013) c5456tl c5456tr
noncomputable def c5456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x84350d6759ce739d6619cc0b0800b0869800140018000), (unpackWindows 6 3 5 0x1eb9801301de77ac0038000), c5456t⟩
theorem c5456tll_closed : every (GhostNGram.checkLocal c5456M c5456S 2) c5456tll.values = true := by
  decide +kernel
theorem c5456tlr_closed : every (GhostNGram.checkLocal c5456M c5456S 2) c5456tlr.values = true := by
  decide +kernel
theorem c5456tl_closed : every (GhostNGram.checkLocal c5456M c5456S 2) c5456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111379080333) c5456tll c5456tlr (by decide +kernel) c5456tll_closed c5456tlr_closed
theorem c5456tr_closed : every (GhostNGram.checkLocal c5456M c5456S 2) c5456tr.values = true := by
  decide +kernel
theorem c5456t_closed : every (GhostNGram.checkLocal c5456M c5456S 2) c5456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658338013) c5456tl c5456tr (by decide +kernel) c5456tl_closed c5456tr_closed
noncomputable def c5456 : VerifiedNonhalting4 := ⟨c5456M,
  GhostNGram.check_neverHalts c5456M c5456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5456t_closed)⟩
noncomputable def c5457M : Machine 4 := unpackMachine4 16680263497
noncomputable def c5457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0fc3f2f3f7c3233f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c5457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5457t⟩
theorem c5457t_closed : every (GhostNGram.checkLocal c5457M c5457S 1) c5457t.values = true := by
  decide +kernel
noncomputable def c5457 : VerifiedNonhalting4 := ⟨c5457M,
  GhostNGram.check_neverHalts c5457M c5457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5457t_closed)⟩
noncomputable def c5458M : Machine 4 := unpackMachine4 16683463497
noncomputable def c5458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5458t⟩
theorem c5458t_closed : every (GhostNGram.checkLocal c5458M c5458S 1) c5458t.values = true := by
  decide +kernel
noncomputable def c5458 : VerifiedNonhalting4 := ⟨c5458M,
  GhostNGram.check_neverHalts c5458M c5458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5458t_closed)⟩
noncomputable def c5459M : Machine 4 := unpackMachine4 16686663497
noncomputable def c5459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0fc3f2f3f7c3233f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c5459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5459t⟩
theorem c5459t_closed : every (GhostNGram.checkLocal c5459M c5459S 1) c5459t.values = true := by
  decide +kernel
noncomputable def c5459 : VerifiedNonhalting4 := ⟨c5459M,
  GhostNGram.check_neverHalts c5459M c5459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5459t_closed)⟩
noncomputable def c5460M : Machine 4 := unpackMachine4 16693063497
noncomputable def c5460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c3c3033f0ffc
noncomputable def c5460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3fbc3f33ffc3ef3f7c320fc8cfe
noncomputable def c5460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5460tl c5460tr
noncomputable def c5460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5460t⟩
theorem c5460tl_closed : every (GhostNGram.checkLocal c5460M c5460S 1) c5460tl.values = true := by
  decide +kernel
theorem c5460tr_closed : every (GhostNGram.checkLocal c5460M c5460S 1) c5460tr.values = true := by
  decide +kernel
theorem c5460t_closed : every (GhostNGram.checkLocal c5460M c5460S 1) c5460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5460tl c5460tr (by decide +kernel) c5460tl_closed c5460tr_closed
noncomputable def c5460 : VerifiedNonhalting4 := ⟨c5460M,
  GhostNGram.check_neverHalts c5460M c5460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5460t_closed)⟩
noncomputable def c5461M : Machine 4 := unpackMachine4 16696263497
noncomputable def c5461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3fbc323ff7ffd0fcbcfdf0f4cfdf0c4030f0c0cfc03c43fd
noncomputable def c5461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5461t⟩
theorem c5461t_closed : every (GhostNGram.checkLocal c5461M c5461S 1) c5461t.values = true := by
  decide +kernel
noncomputable def c5461 : VerifiedNonhalting4 := ⟨c5461M,
  GhostNGram.check_neverHalts c5461M c5461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5461t_closed)⟩
noncomputable def c5462M : Machine 4 := unpackMachine4 16699463497
noncomputable def c5462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd3ff3c3100c3c3033f00f1
noncomputable def c5462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fef0f8cfef3f8ffe
noncomputable def c5462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5462tl c5462tr
noncomputable def c5462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5462t⟩
theorem c5462tl_closed : every (GhostNGram.checkLocal c5462M c5462S 1) c5462tl.values = true := by
  decide +kernel
theorem c5462tr_closed : every (GhostNGram.checkLocal c5462M c5462S 1) c5462tr.values = true := by
  decide +kernel
theorem c5462t_closed : every (GhostNGram.checkLocal c5462M c5462S 1) c5462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5462tl c5462tr (by decide +kernel) c5462tl_closed c5462tr_closed
noncomputable def c5462 : VerifiedNonhalting4 := ⟨c5462M,
  GhostNGram.check_neverHalts c5462M c5462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5462t_closed)⟩
noncomputable def c5463M : Machine 4 := unpackMachine4 16702663497
noncomputable def c5463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfe0fc8cfef0ffcfdf0f4cfdf0c4030f0c0cfc03c7c32
noncomputable def c5463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5463t⟩
theorem c5463t_closed : every (GhostNGram.checkLocal c5463M c5463S 1) c5463t.values = true := by
  decide +kernel
noncomputable def c5463 : VerifiedNonhalting4 := ⟨c5463M,
  GhostNGram.check_neverHalts c5463M c5463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5463t_closed)⟩
noncomputable def c5464M : Machine 4 := unpackMachine4 16645071497
noncomputable def c5464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c70fc33f3c3000c303003f3cfc
noncomputable def c5464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3fcf38fceff3bff2f03b3f2f0c83f23fc83ce
noncomputable def c5464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5464tl c5464tr
noncomputable def c5464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5464t⟩
theorem c5464tl_closed : every (GhostNGram.checkLocal c5464M c5464S 1) c5464tl.values = true := by
  decide +kernel
theorem c5464tr_closed : every (GhostNGram.checkLocal c5464M c5464S 1) c5464tr.values = true := by
  decide +kernel
theorem c5464t_closed : every (GhostNGram.checkLocal c5464M c5464S 1) c5464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5464tl c5464tr (by decide +kernel) c5464tl_closed c5464tr_closed
noncomputable def c5464 : VerifiedNonhalting4 := ⟨c5464M,
  GhostNGram.check_neverHalts c5464M c5464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5464t_closed)⟩
noncomputable def c5465M : Machine 4 := unpackMachine4 16651471497
noncomputable def c5465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd33f3cfc00c0c30f0c00f1
noncomputable def c5465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8c0ef03b3f2c0cbc320fc8ff2
noncomputable def c5465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5465tl c5465tr
noncomputable def c5465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5465t⟩
theorem c5465tl_closed : every (GhostNGram.checkLocal c5465M c5465S 1) c5465tl.values = true := by
  decide +kernel
theorem c5465tr_closed : every (GhostNGram.checkLocal c5465M c5465S 1) c5465tr.values = true := by
  decide +kernel
theorem c5465t_closed : every (GhostNGram.checkLocal c5465M c5465S 1) c5465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5465tl c5465tr (by decide +kernel) c5465tl_closed c5465tr_closed
noncomputable def c5465 : VerifiedNonhalting4 := ⟨c5465M,
  GhostNGram.check_neverHalts c5465M c5465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5465t_closed)⟩
noncomputable def c5466M : Machine 4 := unpackMachine4 16664271497
noncomputable def c5466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc3ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c5466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5466t⟩
theorem c5466t_closed : every (GhostNGram.checkLocal c5466M c5466S 1) c5466t.values = true := by
  decide +kernel
noncomputable def c5466 : VerifiedNonhalting4 := ⟨c5466M,
  GhostNGram.check_neverHalts c5466M c5466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5466t_closed)⟩
noncomputable def c5467M : Machine 4 := unpackMachine4 16667471497
noncomputable def c5467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f303bc0e0fc8032f0c800e33f40f103f7c3000c0c3033f3cfd
noncomputable def c5467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5467t⟩
theorem c5467t_closed : every (GhostNGram.checkLocal c5467M c5467S 1) c5467t.values = true := by
  decide +kernel
noncomputable def c5467 : VerifiedNonhalting4 := ⟨c5467M,
  GhostNGram.check_neverHalts c5467M c5467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5467t_closed)⟩
noncomputable def c5468M : Machine 4 := unpackMachine4 16670671497
noncomputable def c5468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc320fcbc0e03c4cfd00c3c3033f3cfd
noncomputable def c5468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5468t⟩
theorem c5468t_closed : every (GhostNGram.checkLocal c5468M c5468S 1) c5468t.values = true := by
  decide +kernel
noncomputable def c5468 : VerifiedNonhalting4 := ⟨c5468M,
  GhostNGram.check_neverHalts c5468M c5468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5468t_closed)⟩
noncomputable def c5469M : Machine 4 := unpackMachine4 16677071497
noncomputable def c5469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fcbc3e03c4cfd00c3c3033f3cfd
noncomputable def c5469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5469t⟩
theorem c5469t_closed : every (GhostNGram.checkLocal c5469M c5469S 1) c5469t.values = true := by
  decide +kernel
noncomputable def c5469 : VerifiedNonhalting4 := ⟨c5469M,
  GhostNGram.check_neverHalts c5469M c5469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5469t_closed)⟩
noncomputable def c5470M : Machine 4 := unpackMachine4 16680271497
noncomputable def c5470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5470t⟩
theorem c5470t_closed : every (GhostNGram.checkLocal c5470M c5470S 1) c5470t.values = true := by
  decide +kernel
noncomputable def c5470 : VerifiedNonhalting4 := ⟨c5470M,
  GhostNGram.check_neverHalts c5470M c5470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5470t_closed)⟩
noncomputable def c5471M : Machine 4 := unpackMachine4 16683471497
noncomputable def c5471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fcbc3e03c4cfd00c3c3033f3cfd
noncomputable def c5471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5471t⟩
theorem c5471t_closed : every (GhostNGram.checkLocal c5471M c5471S 1) c5471t.values = true := by
  decide +kernel
noncomputable def c5471 : VerifiedNonhalting4 := ⟨c5471M,
  GhostNGram.check_neverHalts c5471M c5471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5471t_closed)⟩
noncomputable def c5472M : Machine 4 := unpackMachine4 16693071497
noncomputable def c5472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0ffcfdf0c83f2f3f00f100c3c3033f0cfd
noncomputable def c5472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5472t⟩
theorem c5472t_closed : every (GhostNGram.checkLocal c5472M c5472S 1) c5472t.values = true := by
  decide +kernel
noncomputable def c5472 : VerifiedNonhalting4 := ⟨c5472M,
  GhostNGram.check_neverHalts c5472M c5472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5472t_closed)⟩
noncomputable def c5473M : Machine 4 := unpackMachine4 16696271497
noncomputable def c5473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fcbc3e03c4cfd00c3c3033f3cfd
noncomputable def c5473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5473t⟩
theorem c5473t_closed : every (GhostNGram.checkLocal c5473M c5473S 1) c5473t.values = true := by
  decide +kernel
noncomputable def c5473 : VerifiedNonhalting4 := ⟨c5473M,
  GhostNGram.check_neverHalts c5473M c5473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5473t_closed)⟩
noncomputable def c5474M : Machine 4 := unpackMachine4 16699471497
noncomputable def c5474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfdf0c8ffc00c3c3033f00f1
noncomputable def c5474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe33fbcfe0ffbffe
noncomputable def c5474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5474tl c5474tr
noncomputable def c5474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5474t⟩
theorem c5474tl_closed : every (GhostNGram.checkLocal c5474M c5474S 1) c5474tl.values = true := by
  decide +kernel
theorem c5474tr_closed : every (GhostNGram.checkLocal c5474M c5474S 1) c5474tr.values = true := by
  decide +kernel
theorem c5474t_closed : every (GhostNGram.checkLocal c5474M c5474S 1) c5474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5474tl c5474tr (by decide +kernel) c5474tl_closed c5474tr_closed
noncomputable def c5474 : VerifiedNonhalting4 := ⟨c5474M,
  GhostNGram.check_neverHalts c5474M c5474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5474t_closed)⟩
noncomputable def c5475M : Machine 4 := unpackMachine4 16702671497
noncomputable def c5475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fcbc3ef0fccfdf3f4cfc00c3c3003c7c32
noncomputable def c5475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5475t⟩
theorem c5475t_closed : every (GhostNGram.checkLocal c5475M c5475S 1) c5475t.values = true := by
  decide +kernel
noncomputable def c5475 : VerifiedNonhalting4 := ⟨c5475M,
  GhostNGram.check_neverHalts c5475M c5475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5475t_closed)⟩
noncomputable def c5476M : Machine 4 := unpackMachine4 16641879497
noncomputable def c5476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f7c320fc80f100c3c3033f0cfd
noncomputable def c5476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5476t⟩
theorem c5476t_closed : every (GhostNGram.checkLocal c5476M c5476S 1) c5476t.values = true := by
  decide +kernel
noncomputable def c5476 : VerifiedNonhalting4 := ⟨c5476M,
  GhostNGram.check_neverHalts c5476M c5476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5476t_closed)⟩
noncomputable def c5477M : Machine 4 := unpackMachine4 16645095497
noncomputable def c5477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1fff33fc3ff00f1f3f30fc33f3c3000c303003f03fc
noncomputable def c5477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffff3b3ce3f38c3ff038ff2ffc83f2f3f7c32cfc83ce
noncomputable def c5477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5477tl c5477tr
noncomputable def c5477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5477t⟩
theorem c5477tl_closed : every (GhostNGram.checkLocal c5477M c5477S 1) c5477tl.values = true := by
  decide +kernel
theorem c5477tr_closed : every (GhostNGram.checkLocal c5477M c5477S 1) c5477tr.values = true := by
  decide +kernel
theorem c5477t_closed : every (GhostNGram.checkLocal c5477M c5477S 1) c5477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5477tl c5477tr (by decide +kernel) c5477tl_closed c5477tr_closed
noncomputable def c5477 : VerifiedNonhalting4 := ⟨c5477M,
  GhostNGram.check_neverHalts c5477M c5477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5477t_closed)⟩
noncomputable def c5478M : Machine 4 := unpackMachine4 16651495497
noncomputable def c5478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc33f3cfc0ff33f03fc3c3000c0c300fc3ff0
noncomputable def c5478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c5478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c5478tll c5478tlr
noncomputable def c5478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03bc0e3fcbff2003bc320fc80323ff7ffdc0cb3f2
noncomputable def c5478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcffcf38fcec33bcce0f3bfce
noncomputable def c5478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c5478trl c5478trr
noncomputable def c5478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5478tl c5478tr
noncomputable def c5478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5478t⟩
theorem c5478tll_closed : every (GhostNGram.checkLocal c5478M c5478S 1) c5478tll.values = true := by
  decide +kernel
theorem c5478tlr_closed : every (GhostNGram.checkLocal c5478M c5478S 1) c5478tlr.values = true := by
  decide +kernel
theorem c5478tl_closed : every (GhostNGram.checkLocal c5478M c5478S 1) c5478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c5478tll c5478tlr (by decide +kernel) c5478tll_closed c5478tlr_closed
theorem c5478trl_closed : every (GhostNGram.checkLocal c5478M c5478S 1) c5478trl.values = true := by
  decide +kernel
theorem c5478trr_closed : every (GhostNGram.checkLocal c5478M c5478S 1) c5478trr.values = true := by
  decide +kernel
theorem c5478tr_closed : every (GhostNGram.checkLocal c5478M c5478S 1) c5478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c5478trl c5478trr (by decide +kernel) c5478trl_closed c5478trr_closed
theorem c5478t_closed : every (GhostNGram.checkLocal c5478M c5478S 1) c5478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5478tl c5478tr (by decide +kernel) c5478tl_closed c5478tr_closed
noncomputable def c5478 : VerifiedNonhalting4 := ⟨c5478M,
  GhostNGram.check_neverHalts c5478M c5478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5478t_closed)⟩
noncomputable def c5479M : Machine 4 := unpackMachine4 16664295497
noncomputable def c5479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffcfff00f133f3cfc00c3c3003f03fc
noncomputable def c5479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc3f233f7cfdf0cbc0e
noncomputable def c5479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c5479tl c5479tr
noncomputable def c5479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5479t⟩
theorem c5479tl_closed : every (GhostNGram.checkLocal c5479M c5479S 1) c5479tl.values = true := by
  decide +kernel
theorem c5479tr_closed : every (GhostNGram.checkLocal c5479M c5479S 1) c5479tr.values = true := by
  decide +kernel
theorem c5479t_closed : every (GhostNGram.checkLocal c5479M c5479S 1) c5479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c5479tl c5479tr (by decide +kernel) c5479tl_closed c5479tr_closed
noncomputable def c5479 : VerifiedNonhalting4 := ⟨c5479M,
  GhostNGram.check_neverHalts c5479M c5479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5479t_closed)⟩
noncomputable def c5480M : Machine 4 := unpackMachine4 16667495497
noncomputable def c5480tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x194e080007199a9d3bd60000e08ef58003a9d0000000ca0400066a32810000c666a74003a38ccd801de01d76b0003f18ccd8000e000de5000000001807ace00006000003335180000f9a8de50003c38ccd8
noncomputable def c5480tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xefd80039d701de000163c077b33558f3bd7c666158efd8008e4e3bd6c666158077811c66e000e8e318f8000438cb1e01deccc38b9fb9800040e0000c658e0800071963820001c632c78003e61c63e
noncomputable def c5480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88494978) c5480tl c5480tr
noncomputable def c5480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x661c0239c6658ccb33566610e311c6718c00119a8c0018000), (unpackWindows 5 3 5 0x1dfb01de77ac0038000), c5480t⟩
theorem c5480tl_closed : every (GhostNGram.checkLocal c5480M c5480S 2) c5480tl.values = true := by
  decide +kernel
theorem c5480tr_closed : every (GhostNGram.checkLocal c5480M c5480S 2) c5480tr.values = true := by
  decide +kernel
theorem c5480t_closed : every (GhostNGram.checkLocal c5480M c5480S 2) c5480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88494978) c5480tl c5480tr (by decide +kernel) c5480tl_closed c5480tr_closed
noncomputable def c5480 : VerifiedNonhalting4 := ⟨c5480M,
  GhostNGram.check_neverHalts c5480M c5480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5480t_closed)⟩
noncomputable def c5481M : Machine 4 := unpackMachine4 16670695497
noncomputable def c5481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc0ef0c83f230fccfdfff00f10ff0030f0c0cfc3ff3cfd
noncomputable def c5481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5481t⟩
theorem c5481t_closed : every (GhostNGram.checkLocal c5481M c5481S 1) c5481t.values = true := by
  decide +kernel
noncomputable def c5481 : VerifiedNonhalting4 := ⟨c5481M,
  GhostNGram.check_neverHalts c5481M c5481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5481t_closed)⟩
noncomputable def c5482M : Machine 4 := unpackMachine4 16677095497
noncomputable def c5482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fcbcfdf0cbc3e03c4ffcfff0cfc00c3c300ff0cfd
noncomputable def c5482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5482t⟩
theorem c5482t_closed : every (GhostNGram.checkLocal c5482M c5482S 1) c5482t.values = true := by
  decide +kernel
noncomputable def c5482 : VerifiedNonhalting4 := ⟨c5482M,
  GhostNGram.check_neverHalts c5482M c5482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5482t_closed)⟩
noncomputable def c5483M : Machine 4 := unpackMachine4 16680295497
noncomputable def c5483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c3c3033f0ffc
noncomputable def c5483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3fbc3f33ffc3ef3f7c320fc8cfe
noncomputable def c5483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5483tl c5483tr
noncomputable def c5483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5483t⟩
theorem c5483tl_closed : every (GhostNGram.checkLocal c5483M c5483S 1) c5483tl.values = true := by
  decide +kernel
theorem c5483tr_closed : every (GhostNGram.checkLocal c5483M c5483S 1) c5483tr.values = true := by
  decide +kernel
theorem c5483t_closed : every (GhostNGram.checkLocal c5483M c5483S 1) c5483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5483tl c5483tr (by decide +kernel) c5483tl_closed c5483tr_closed
noncomputable def c5483 : VerifiedNonhalting4 := ⟨c5483M,
  GhostNGram.check_neverHalts c5483M c5483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5483t_closed)⟩
noncomputable def c5484M : Machine 4 := unpackMachine4 16683495497
noncomputable def c5484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fcbcfdf0cbc3e03c4ffcfff0cfc00c3c300ff0cfd
noncomputable def c5484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5484t⟩
theorem c5484t_closed : every (GhostNGram.checkLocal c5484M c5484S 1) c5484t.values = true := by
  decide +kernel
noncomputable def c5484 : VerifiedNonhalting4 := ⟨c5484M,
  GhostNGram.check_neverHalts c5484M c5484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5484t_closed)⟩
noncomputable def c5485M : Machine 4 := unpackMachine4 16693095497
noncomputable def c5485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc3f2f3f7c32f0f80f13ff3ffcf3f0030f0c0cfc0ff0cfd
noncomputable def c5485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5485t⟩
theorem c5485t_closed : every (GhostNGram.checkLocal c5485M c5485S 1) c5485t.values = true := by
  decide +kernel
noncomputable def c5485 : VerifiedNonhalting4 := ⟨c5485M,
  GhostNGram.check_neverHalts c5485M c5485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5485t_closed)⟩
noncomputable def c5486M : Machine 4 := unpackMachine4 16696295497
noncomputable def c5486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fcbcfdf0cbc3e03c4ffcfff0cfc00c3c300ff0cfd
noncomputable def c5486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5486t⟩
theorem c5486t_closed : every (GhostNGram.checkLocal c5486M c5486S 1) c5486t.values = true := by
  decide +kernel
noncomputable def c5486 : VerifiedNonhalting4 := ⟨c5486M,
  GhostNGram.check_neverHalts c5486M c5486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5486t_closed)⟩
noncomputable def c5487M : Machine 4 := unpackMachine4 16699495497
noncomputable def c5487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc80f133f7cfd0ff0ffc00c3c3033f3ffc
noncomputable def c5487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbffe33fbcfe0ffbc3f
noncomputable def c5487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5487tl c5487tr
noncomputable def c5487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5487t⟩
theorem c5487tl_closed : every (GhostNGram.checkLocal c5487M c5487S 1) c5487tl.values = true := by
  decide +kernel
theorem c5487tr_closed : every (GhostNGram.checkLocal c5487M c5487S 1) c5487tr.values = true := by
  decide +kernel
theorem c5487t_closed : every (GhostNGram.checkLocal c5487M c5487S 1) c5487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5487tl c5487tr (by decide +kernel) c5487tl_closed c5487tr_closed
noncomputable def c5487 : VerifiedNonhalting4 := ⟨c5487M,
  GhostNGram.check_neverHalts c5487M c5487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5487t_closed)⟩
noncomputable def c5488M : Machine 4 := unpackMachine4 16702695497
noncomputable def c5488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fcbcfdf0cbc3e03c4ffcfff0cfc00c3c300ff0cfd
noncomputable def c5488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5488t⟩
theorem c5488t_closed : every (GhostNGram.checkLocal c5488M c5488S 1) c5488t.values = true := by
  decide +kernel
noncomputable def c5488 : VerifiedNonhalting4 := ⟨c5488M,
  GhostNGram.check_neverHalts c5488M c5488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5488t_closed)⟩
noncomputable def c5489M : Machine 4 := unpackMachine4 16645103497
noncomputable def c5489tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee767ad8ec739d9eb63b237a00039e4a4fc000e3b007767ad8ec9dd000006000038003894000000006022b380001809ace0000600003f5b9894
noncomputable def c5489tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d6e4a07d1f67ad8ec8de801e67d000000032819f9d9eb63b0f1f67ad8ecf39d9eb63b2f4767ad8ec8f9d9eb63b1d1f67ad8ec
noncomputable def c5489tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810896373996) c5489tlll c5489tllr
noncomputable def c5489tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c7c3cf5b167e88079eadbd2601e7ab40038f3d6c5a4ee000f6840788079eadf456000f2769358003c9d00019eb72763e88079ead
noncomputable def c5489tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3a39eb77e4078e7addf93ba39eb77e5ce8e7addf93c6f9eb7745d1be7addd1f47c3cf5b1693f0f3d6c58de83cf5b37d1be7addd1
noncomputable def c5489tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2001202304709) c5489tlrl c5489tlrr
noncomputable def c5489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036563528861) c5489tll c5489tlr
noncomputable def c5489trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1b8f3da36000fd6edd1800000653820000dc94e0a93b800040e3c560000e0bd1580003828fa39eb77e67e8e7addf9bd279eb77e69358000382
noncomputable def c5489trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf47dd6edd1a7e775bb7463c7dd6edd19d1f75bb746f39dd6edd1af4775bb7463b9dd6edd19ce775bb746a39dd6edd1a3e775bb746
noncomputable def c5489trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32067270470) c5489trll c5489trlr
noncomputable def c5489trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x746e01e69dbce8f5bbf5e8fa3d6efd7a7e8f5bbf5e3ba3d6efd79ce8f5bbf5e8de9d6edd3af49807bf5e01e3d6efd7a8e8f5bbf5e
noncomputable def c5489trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e39eb6f9fce88f3dbb78fa23cf6edef498003be73ba23cf6eddce88f3dbb701e2000163e7e8800058fbd26000163e8e88f3dbb7
noncomputable def c5489trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4199270554230) c5489trrl c5489trrr
noncomputable def c5489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2834533431110) c5489trl c5489trr
noncomputable def c5489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4185688563193) c5489tl c5489tr
noncomputable def c5489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x79ef5b900f39eb40018000), (unpackWindows 30 3 5 0x293f7a3e747c78fa93bfa37746e78de37a5e939fa31f47ce8d1d173a27744078cfce8f9d7a3bce751ce739c7738077526bf45678ac0038000), c5489t⟩
theorem c5489tlll_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489tlll.values = true := by
  decide +kernel
theorem c5489tllr_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489tllr.values = true := by
  decide +kernel
theorem c5489tll_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810896373996) c5489tlll c5489tllr (by decide +kernel) c5489tlll_closed c5489tllr_closed
theorem c5489tlrl_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489tlrl.values = true := by
  decide +kernel
theorem c5489tlrr_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489tlrr.values = true := by
  decide +kernel
theorem c5489tlr_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2001202304709) c5489tlrl c5489tlrr (by decide +kernel) c5489tlrl_closed c5489tlrr_closed
theorem c5489tl_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036563528861) c5489tll c5489tlr (by decide +kernel) c5489tll_closed c5489tlr_closed
theorem c5489trll_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489trll.values = true := by
  decide +kernel
theorem c5489trlr_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489trlr.values = true := by
  decide +kernel
theorem c5489trl_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32067270470) c5489trll c5489trlr (by decide +kernel) c5489trll_closed c5489trlr_closed
theorem c5489trrl_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489trrl.values = true := by
  decide +kernel
theorem c5489trrr_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489trrr.values = true := by
  decide +kernel
theorem c5489trr_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4199270554230) c5489trrl c5489trrr (by decide +kernel) c5489trrl_closed c5489trrr_closed
theorem c5489tr_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2834533431110) c5489trl c5489trr (by decide +kernel) c5489trl_closed c5489trr_closed
theorem c5489t_closed : every (GhostNGram.checkLocal c5489M c5489S 2) c5489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4185688563193) c5489tl c5489tr (by decide +kernel) c5489tl_closed c5489tr_closed
noncomputable def c5489 : VerifiedNonhalting4 := ⟨c5489M,
  GhostNGram.check_neverHalts c5489M c5489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5489t_closed)⟩
noncomputable def c5490M : Machine 4 := unpackMachine4 16648303497
noncomputable def c5490tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x197cb647400000000c50100001f2d9140473c90000d91d0001df2d93c50000745144f740000000000c00f247000003000001c00033c5000074d144f74
noncomputable def c5490tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3d75114d34d14f5d4653453453d75114534d14f5d44d14d3453d75134514d14f5d4453453450001d345174c400070d97cb3d3d75114514d14f5d44d345345
noncomputable def c5490tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1988573421349) c5490tlll c5490tllr
noncomputable def c5490tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3d75114d34d34f5d46534534d3d75114534d34f5d44d14d34d3d75134514d34f5d44534534d3d75194d34d14f5d40d94d3453d75114514d34f5d44d34534d
noncomputable def c5490tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1145175a473d74d34dd511cf5d94d3754473d70d94dd511cf5d1453754473d74d14dd513d75194d34d34f5d40d94d34d3d75000d94d3473d74534dd51
noncomputable def c5490tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 270292177179469) c5490tlrl c5490tlrr
noncomputable def c5490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 270292177179461) c5490tll c5490tlr
noncomputable def c5490trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1cf80365345d473e04534d1751cf8134d345d473e06534d1750073194d145d473e04514d17500069345145d401cc453451750073134d145d473e04d14d175
noncomputable def c5490trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d345d30f800004517470200001145d687873d70d97d42e1cf2400001c080000003147020073d14d1760401cf4d345d810073d94d1760400002d914702
noncomputable def c5490trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 270290885432189) c5490trll c5490trlr
noncomputable def c5490trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1cf5c3653511873d74534d4461cf5d34d3511873d76534d4461cf5d94d1511873d74514d4461cf5d3451511873d7453454461cf5d34d1511873d74d14d446
noncomputable def c5490trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1cf65f2d7670073d14d15d1c01cf4d3457470073d94d15d1c01cf451457470073d34dd817801cf6537605e0073c0000243c01cf4d145747
noncomputable def c5490trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1989731115102) c5490trrl c5490trrr
noncomputable def c5490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127368414123078) c5490trl c5490trr
noncomputable def c5490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 112828109173) c5490tl c5490tr
noncomputable def c5490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x365f7cb6400d90d94d94d34d34d14d34d14d14536534534d14534534514514597cb0000c0000), (unpackWindows 5 3 6 0x73d70073c73c90001c0000), c5490t⟩
theorem c5490tlll_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490tlll.values = true := by
  decide +kernel
theorem c5490tllr_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490tllr.values = true := by
  decide +kernel
theorem c5490tll_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1988573421349) c5490tlll c5490tllr (by decide +kernel) c5490tlll_closed c5490tllr_closed
theorem c5490tlrl_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490tlrl.values = true := by
  decide +kernel
theorem c5490tlrr_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490tlrr.values = true := by
  decide +kernel
theorem c5490tlr_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 270292177179469) c5490tlrl c5490tlrr (by decide +kernel) c5490tlrl_closed c5490tlrr_closed
theorem c5490tl_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 270292177179461) c5490tll c5490tlr (by decide +kernel) c5490tll_closed c5490tlr_closed
theorem c5490trll_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490trll.values = true := by
  decide +kernel
theorem c5490trlr_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490trlr.values = true := by
  decide +kernel
theorem c5490trl_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 270290885432189) c5490trll c5490trlr (by decide +kernel) c5490trll_closed c5490trlr_closed
theorem c5490trrl_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490trrl.values = true := by
  decide +kernel
theorem c5490trrr_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490trrr.values = true := by
  decide +kernel
theorem c5490trr_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1989731115102) c5490trrl c5490trrr (by decide +kernel) c5490trrl_closed c5490trrr_closed
theorem c5490tr_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127368414123078) c5490trl c5490trr (by decide +kernel) c5490trl_closed c5490trr_closed
theorem c5490t_closed : every (GhostNGram.checkLocal c5490M c5490S 2) c5490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 112828109173) c5490tl c5490tr (by decide +kernel) c5490tl_closed c5490tr_closed
noncomputable def c5490 : VerifiedNonhalting4 := ⟨c5490M,
  GhostNGram.check_neverHalts c5490M c5490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5490t_closed)⟩
noncomputable def c5491M : Machine 4 := unpackMachine4 16651503497
noncomputable def c5491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc03c70f133f3cfc00c0c30f0c0ffc
noncomputable def c5491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c5491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c5491tll c5491tlr
noncomputable def c5491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bff2003b00e0fcb3f200cb032f0c8ff2
noncomputable def c5491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff3bc3ff3ff3cec33bcce0f38fce
noncomputable def c5491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c5491trl c5491trr
noncomputable def c5491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5491tl c5491tr
noncomputable def c5491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5491t⟩
theorem c5491tll_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491tll.values = true := by
  decide +kernel
theorem c5491tlr_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491tlr.values = true := by
  decide +kernel
theorem c5491tl_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c5491tll c5491tlr (by decide +kernel) c5491tll_closed c5491tlr_closed
theorem c5491trl_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491trl.values = true := by
  decide +kernel
theorem c5491trr_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491trr.values = true := by
  decide +kernel
theorem c5491tr_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c5491trl c5491trr (by decide +kernel) c5491trl_closed c5491trr_closed
theorem c5491t_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5491tl c5491tr (by decide +kernel) c5491tl_closed c5491tr_closed
noncomputable def c5491 : VerifiedNonhalting4 := ⟨c5491M,
  GhostNGram.check_neverHalts c5491M c5491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5491t_closed)⟩
noncomputable def c5492M : Machine 4 := unpackMachine4 16664303497
noncomputable def c5492tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x768073aa5000f57556d4ed4800399d0000eaae6740004eab99d000f55cda50000000328100000000601a938000180000e000da500005573281
noncomputable def c5492tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db3aae33ced88e7572e01da000123c076baab8cf00000194e080002e6538201daeabab14076ceaeac53b520000e08ed8d5d572e
noncomputable def c5492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954684853) c5492tl c5492tr
noncomputable def c5492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x73ad5d5aae601ce7573aae9d56eaac0018000), (unpackWindows 4 3 5 0x1da76a40038000), c5492t⟩
theorem c5492tl_closed : every (GhostNGram.checkLocal c5492M c5492S 2) c5492tl.values = true := by
  decide +kernel
theorem c5492tr_closed : every (GhostNGram.checkLocal c5492M c5492S 2) c5492tr.values = true := by
  decide +kernel
theorem c5492t_closed : every (GhostNGram.checkLocal c5492M c5492S 2) c5492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954684853) c5492tl c5492tr (by decide +kernel) c5492tl_closed c5492tr_closed
noncomputable def c5492 : VerifiedNonhalting4 := ⟨c5492M,
  GhostNGram.check_neverHalts c5492M c5492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5492t_closed)⟩
noncomputable def c5493M : Machine 4 := unpackMachine4 16667503497
noncomputable def c5493tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c560000e080788077ead000e3bf5b140005fadb9d0000eddca04f158003b9d0001e76ee740000003281000e8f3b780003cbcede0000fd6de25000000001808ace00006000038003894000eedde25000075b7281
noncomputable def c5493tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78f9dbadf01e2000163c078dfadadf3c6a8f391b8078f9c8f5601e37ecbd58f1acbce46e000ee479d180004bcec1e3c6a3bf64d800079d83820000db94e080006ee538200008f3b078003f65e746
noncomputable def c5493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c5493tl c5493tr
noncomputable def c5493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3b2f391e1dfbe76ddbbf5b700ef7eca5e723cebf5be7200018000), (unpackWindows 4 3 5 0x1e278ac0038000), c5493t⟩
theorem c5493tl_closed : every (GhostNGram.checkLocal c5493M c5493S 2) c5493tl.values = true := by
  decide +kernel
theorem c5493tr_closed : every (GhostNGram.checkLocal c5493M c5493S 2) c5493tr.values = true := by
  decide +kernel
theorem c5493t_closed : every (GhostNGram.checkLocal c5493M c5493S 2) c5493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c5493tl c5493tr (by decide +kernel) c5493tl_closed c5493tr_closed
noncomputable def c5493 : VerifiedNonhalting4 := ⟨c5493M,
  GhostNGram.check_neverHalts c5493M c5493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5493t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
