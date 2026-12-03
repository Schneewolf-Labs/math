import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c679M : Machine 4 := unpackMachine4 14110705467
noncomputable def c679tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4be77a5e8a0ef480027c400277a5e8a0ef9c697a284be71a5e8a0ef9de97a284be601468a00098051a283be601468a12f480001000000000040004480001006bd20000400009c697a28
noncomputable def c679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de28d2f35e978a34bcd035e000a29400200028a57a5e000a2940000a34bcd4bd34bd1f70003d2f47dc3bd34bd1f70ef48a347dc001a0009f100038a347dc4bd228d1f700000002201
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583060420) c679tll c679tlr
noncomputable def c679trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bd31a5d4f92f4c69753e001a01454f8ef4805153e4bd201454f8003c69753e035e0001228002000048a7a5e0001228000469738201df4bd2f35e97d2f4bcd00017a5ce080000051692
noncomputable def c679trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7a5f4baa69c0000a2a9b77a5e28aa69c00052ea99f01de28aa69c077d2ea9a701df7a5d348077c6974d27a5f1a5d34807780514d23bd37a5d4f92f4de9753e7a5e0145349e97de974d2
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038710078) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86985677) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17a5e34bd2f4146801440010000), (unpackWindows 9 3 5 0x1af7a5e03bc006a5e93bd2001c0020000), c679t⟩
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  decide +kernel
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583060420) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038710078) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86985677) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 16670705467
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8f032000f4f03dfc0f4f03cfc0f3f0000000030000c0f00001
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333ffc3c830ce003c830f23c3c8f0ce
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 20510705467
noncomputable def c681tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c00cc03f300003003c00000003000fc003fc00
noncomputable def c681tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc0ccf3f33c003f03c3cff300303cfc0f3fc3c
noncomputable def c681tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c681tlll c681tllr
noncomputable def c681tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d000040301000f4fcfcfc3f00cfc0f3f3fcfc
noncomputable def c681tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c800323c0c8f33d030f4fc3dff0f7f33d
noncomputable def c681tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c681tlrl c681tlrr
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c681tll c681tlr
noncomputable def c681trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf23c3cbf0f2033cbf3323f0cbfc323ccc800f2
noncomputable def c681trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3bfc0e0cc383c0e0c038f00efc038fc0e
noncomputable def c681trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c681trll c681trlr
noncomputable def c681trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03fff338003f0c0fc3cce0c338f0cefc338fcce
noncomputable def c681trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfffc3f030fc3c3f3f0fc033f
noncomputable def c681trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c681trrl c681trrr
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c681t⟩
theorem c681tlll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlll.values = true := by
  decide +kernel
theorem c681tllr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tllr.values = true := by
  decide +kernel
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c681tlll c681tllr (by decide +kernel) c681tlll_closed c681tllr_closed
theorem c681tlrl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlrl.values = true := by
  decide +kernel
theorem c681tlrr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlrr.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c681tlrl c681tlrr (by decide +kernel) c681tlrl_closed c681tlrr_closed
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trll.values = true := by
  decide +kernel
theorem c681trlr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trlr.values = true := by
  decide +kernel
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c681trll c681trlr (by decide +kernel) c681trll_closed c681trlr_closed
theorem c681trrl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trrl.values = true := by
  decide +kernel
theorem c681trrr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trrr.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c681trrl c681trrr (by decide +kernel) c681trrl_closed c681trrr_closed
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 23070705467
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7a8a2abcc000ea9aaf32b7a80027c4000e28aaf30f7a8a2abccabd2000040000680027c40000000040004480001006bd20000400f7a80027c4
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd5e00012280004d53382000800012280d7800048a035e000a296f5780028a5adeaa9aaf3000000022010008000a2940004553382
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063719971788) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf154d578006805153e3dea01454fab7a805153ebd6f154eaa807bcd53aaa01ee0146aaaf5b8051aaa01ef154eaaaf5bcd53aaa
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6ea9aa75c07b8a2a9d7bd6e28aa75c07baa6a9d7adeb354d5780002a6a99fadeb154d578003cd5355e3deb354d5780000a2a9b7
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063748187486) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 333458) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1354e2a9805154d428a80010000), (unpackWindows 10 3 5 0x2f5b80f7adea7bd6f5781af001a001c0020000), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063719971788) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063748187486) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 333458) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 21806705467
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f40001000f4f03d0c0f033fc000003000fc0003ffc
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf23fff400323c0c80ffd00ff433fd3cff43ffd
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f03ff83ffe3fff833fe0c3f8f0fe00ff8f3fe
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffcffc3fff3fffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 2622705467
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x430fc3c3f3f0fc0c0f0f03c000003000fc003f03c
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032303f7c0fd000cbf03d300f7c03d3c0f400fd
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8f3f2fcfc8f03efc3c803f2003c830f23c3c833f2
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf00f3c33cf3cf3cf0cf3c3fbf0fe0c33ff0cf
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 7742705467
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf3f03c0ccf0f33c03c0033c0000003000fc000303c
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f40c01000f4f03d3c3f3f0fc0fcf0ff3cffcf00001
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbf0f2033c833f203cc800f2000c8f032fc0c8f0f2
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c03cf0cf3cf3cffc3f8f0cffc0f830fe3c3fbf0cf
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 14142705467
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f40032000f7f0fc00004f03d0c3f0f03cfc0f3f0000000030000c0f0f0fc
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcf0fffc3fc33fffc3f830fe3c3f8f03efc0c800f2fc0f830ff
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 16702705467
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803ff000c8f032003c80001000f7f0000000030000c0f0f03d
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 20542705467
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x32000f4f03d000040ffc0fff00f0100ff0303c0c3f3f00000000300003f0033fc
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0cffc0fff0c3fc3ffe3fff803ff0cff830fe3c3f80ff2003c803f23c0f8f3fe
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 65905487
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004c3c00030003003c3c
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccf2f3c80f2c0f4032c0cb0f2
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 129905487
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbc03c3c803203c8cf200f4001c004c3c0000c00f0f303d
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 193905487
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333cbcf203c8032c0cb0f200f4001c004c3c0000c00f0f303d
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 469105487
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c0004f000000c000c00cc0
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3033bc03fc0c3320cf4f3d00c80f2
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 472305487
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef00cc3d00c80f200043010000c0030f003d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 475505487
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf000100f4cc00000c003c00c3c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f23cf40320cc80ce
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 478705487
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf000100f4cc00000c003c00c3c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00c303fc0c0f23cf40320cc80ce
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 504305487
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef00cc3d00c80f200043c10000c0030f003d
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 533105487
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0303c800e303800100f403c0000c0030f0032
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 536305487
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c80f230380010000c0030f003d
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 539505487
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e000403d0000c0030f0032
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1857905487
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70013007c0130f3c3c00030003000001
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc03303f0f200cb03203c8cf2
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 3137905487
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccf203cb0f2f3cb03dc00403df0f00003000c3c0004032
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 4417905487
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f700100f7c3c0000c0030f0001
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303ccf2c0c80f2c3cbcf2
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 8257905487
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03c8c03f00c00100f403c0000c0030f0032
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 9537905487
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f2f00c0010000c0030f003d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 15937905487
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc007c0100f7c3c0000c0030f0001
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fccf2c0c80f2c3cbcf2
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 21057905487
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203cbc0303f00010000c0030f003d
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 725105487
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dfcf00010cf0c3cf0f0f3c3300f00fc03c000000c000c03cc0
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0ccccef33bf3303c80320cc8f3df0f433dfcf40ce
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 728305487
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33f3cfcce0338ccef0cc0320cc8f3df0f433dfcf40f2
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 731505487
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f40013cf3f3c00f4c3c3303cc03c000003003c00fc03c3c
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccccefc380cef33830e303bc0e03cbf3d00c83320038f0e
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 769905487
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccf2f3c80f200cb032c3c803dc007c01f0f00003000c3c000703d
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 853105487
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf303f0033003000000c00f000f00
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7f3cf0f033c3cf0001
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3203cbc323cf7f3d00c8332
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfccefc380ce333bc33
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
