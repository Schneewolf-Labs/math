import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c785M : Machine 4 := unpackMachine4 14126696677
noncomputable def c785tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x233ab7798b40000000c80633a8f798b48cea01de2d00070f798b4001cdde62d0002000048c8cea0001232a9380001800000000060089380001808cd6000060000700778b4
noncomputable def c785tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ceadde5b140e8807bccd001c3de5b1633a8f796c5001cdde5b15d198003dadac66000f6b400200776a50112000ee767548003b9d8cea01dda940006f2d739
noncomputable def c785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15652625) c785tll c785tlr
noncomputable def c785trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x275880039de03a201ee79a7548000382ac67bcb7754044800038203a2000e779d198eeddd5ac663bb77540e8e5bbccd03a376ef336758ddbbccd9d6396ef335d19ef2ddd5
noncomputable def c785trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7467bcb6bbeb19ef2daefac66000ebbdd198eedaefac663bb6bbdd19800058fac66000163c0e8e5bb9e603a376ee79a758ddbb9e69d6396ee799d198003aef
noncomputable def c785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703816636902) c785trl c785trr
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703816637645) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32ddddbb00f6dde47bc8077de5a3bb40018000), (unpackWindows 10 3 5 0x233ad63374673ac40e8800e9d5202240020000), c785t⟩
theorem c785tll_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tll.values = true := by
  decide +kernel
theorem c785tlr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tlr.values = true := by
  decide +kernel
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15652625) c785tll c785tlr (by decide +kernel) c785tll_closed c785tlr_closed
theorem c785trl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785trl.values = true := by
  decide +kernel
theorem c785trr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785trr.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703816636902) c785trl c785trr (by decide +kernel) c785trl_closed c785trr_closed
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703816637645) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 15406696677
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c1fc307c3fcfc00400c1000f3c03c000c3c0303c0c003fc
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fe3c0fc3032cc0c830fecc3f403fd3ff07ffc10c3f7c3fd
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 16686696677
noncomputable def c787tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8cd6000ee76b358003b9d0000000c8040000eed7110112000ee7400700778b4001d7de62d26b380001800000000060089380001800008000123000767798b4
noncomputable def c787tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x233aef3bccdacebbcef33633a8efbccdacea3bef3340e8ef3bccd001d7de5b1400767796c5746601df6b67598077dad0001bcb5ce40e88efbccd
noncomputable def c787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537360037) c787tll c787tlr
noncomputable def c787trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe88efb9e68cea3bee7980e880039de8cea000e77ab3a80039de01120000e0a33580003829d677de7755d19e779dd59d679de7756b358000382
noncomputable def c787trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d19e779aef9d679de6bbe7598077aef74677de6bbe759df79aef7466000163e759800058f03a3bcee79a33aef3b9e6acebbcee799d198077aef
noncomputable def c787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970656684518) c787trl c787trr
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999810043349) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bcec77de779bef201dc0018000), (unpackWindows 11 3 5 0x159d633aceb374660744007566b8cd602240020000), c787t⟩
theorem c787tll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tll.values = true := by
  decide +kernel
theorem c787tlr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlr.values = true := by
  decide +kernel
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537360037) c787tll c787tlr (by decide +kernel) c787tll_closed c787tlr_closed
theorem c787trl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trl.values = true := by
  decide +kernel
theorem c787trr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trr.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970656684518) c787trl c787trr (by decide +kernel) c787trl_closed c787trr_closed
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999810043349) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 21806696677
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe3c0fc30fd00ff4303200ff000c1000c0f030000f00fc1
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 23086696677
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe3c0fc30fd00ff4303200ff000c1000c0f030000f00fc1
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 10302696677
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc0304ff000c3c3033c003c
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe033cc3e0ff4c320cc8cfe
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 1294704677
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc320f380c100c3c3000f0cfd
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 2574704677
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f4c3c00c3c3000f00c1
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f3bfce033c3cef0c80f2c3cb3ce
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 7694704677
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x63a6e9a8626ae9ba6a0002006e9a8626a01ba6a2a9a806e9a80008000123189a800048c000000006008938000180aa4e0000602a9a800048c
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1354800389d0001374d8c400000032010000374d844044800389d0018e9b933189aba6e4cc001801b933189a806e4ccaa6a01b9332a9aba6e4cc
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927752571304) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x189aba71526aa6ae9c549989a8071526aa6a01c54980063a7152601120000e0935480003824d52374e3540c4cdd38d54d53374e3540020071526
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc54dd37474d55374dd1d35500037470314374dd1d3550dd37470313374eae9354cdd3aba4d52000eae80c48dd3aba4d52374eae80450003747
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52747582138) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52762065109) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26e98dd374dc01b80018000), (unpackWindows 8 3 5 0xaa6ac4d400626a9031202240020000), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927752571304) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52747582138) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52762065109) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 10254704677
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff03cfc3f3f00ffc0f0f0fc3c3f030000c0f0300c3c033f0
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff430323cff40ffd0fff4f0fd00ff400c10cff03ffc0c3f433fd
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf380fce3c33803ce0cf383f323fcc8f33200cc8333203cc80ff2
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcff3f3cc3cff0f3c0fcf3033fc0cf3ff3bc00f0033c03cf
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 14094704677
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffce03ff3cef0c83ce3f3bcfdc304cfd30f0030f0c003c0304c32
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 15374704677
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c3030f0c303c
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3ce00ff0ce33f4c3203383ce
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 20494704677
noncomputable def c797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f003fc03ff03c3c003f0000c0f0300c3c033f0
noncomputable def c797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff430fd00ff433fd0fff000c100ff033fc03ff00fc1
noncomputable def c797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c797tll c797tlr
noncomputable def c797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff38f3ce03f383fce3c33803ce0c0c80ff20c33833ce
noncomputable def c797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fff00fc00ff303fcc3ff
noncomputable def c797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c797trl c797trr
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c797t⟩
theorem c797tll_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tll.values = true := by
  decide +kernel
theorem c797tlr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tlr.values = true := by
  decide +kernel
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c797tll c797tlr (by decide +kernel) c797tll_closed c797tlr_closed
theorem c797trl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trl.values = true := by
  decide +kernel
theorem c797trr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trr.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c797trl c797trr (by decide +kernel) c797trl_closed c797trr_closed
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 414704677
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c3cfc0fff0000f0fc30000c0f030030c0ff30
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030fcc803ce03f3830320c3f43cfd0fff43c32
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 606704677
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4003c030f000c13fcc0f3f0000c0f0303f0c0fff0
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0303f3800030300c3f320fff430320f0c803ce
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 1246704677
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc03ce03ccc0cf30030430fd000c0f030000f03032
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 1326704677
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe333ccfd30c83fec0f00c100c3c3000f30c1
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 2606704677
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f703d33f7c3c00c3c3000f00c1
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fef0c8cf2f3c8ffe
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 7726704677
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf3f3c0307c3c00c3c3000f033c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3ffbffe333fcf230cbc3233c83fe
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 9006704677
noncomputable def c804tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bf79843300efd8070cc03bf63843300efdc210cc000080001231afd800048c000000006008938000180da4e0000600efd8003cc0
noncomputable def c804tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xefde739cc03bf79867300efd8f39cc03bf70ce7300efd8e19cc03bf70cc3300efde730cc03bf601e7300efdc219cc0
noncomputable def c804tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030136990912) c804tlll c804tllr
noncomputable def c804tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe3cc2eb40020070bad6bf601c2eb4006c210bad0000000c804044800399d000e3841f70003c2107dc000f9841f71fb4800399d
noncomputable def c804tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x778f399ed01de38667b4077c2199ed01df98667b40006610bd5000f9cc2eb40d78e10bd500010842f5407780799ed
noncomputable def c804tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009978285) c804tlrl c804tlrr
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1745291228) c804tll c804tlr
noncomputable def c804trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe3ccd6f800200735a66bf601cd6980004217ab60001085ce080000e1769201df9ce67b404480003827ed20000e080006617a9e
noncomputable def c804trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77c330dc201df0843708077e610dc201de3cc37080778070dc2000f9ccd6f8006c2175be035e000f7080778e10dc2
noncomputable def c804trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009989054) c804trll c804trlr
noncomputable def c804trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d79ce613c075e61984f01d63ce613c075c33984f01d601e613c0758e1984f035e385ebb8045800384f7ed6000e13c075c21984f
noncomputable def c804trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xae73085f002b984217c00a8f3085f002b0cc217c00ac21085f0356384217c00a8e1085f0357084217c0d5e61085f
noncomputable def c804trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853949937759) c804trrl c804trrr
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32186240450) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32148527597) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xce730ce479ce6198432386403ce73086603cc330842101c2001c00018000), (unpackWindows 9 3 5 0x35fb035e03bc006bf690112001c0020000), c804t⟩
theorem c804tlll_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlll.values = true := by
  decide +kernel
theorem c804tllr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tllr.values = true := by
  decide +kernel
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030136990912) c804tlll c804tllr (by decide +kernel) c804tlll_closed c804tllr_closed
theorem c804tlrl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlrl.values = true := by
  decide +kernel
theorem c804tlrr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlrr.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009978285) c804tlrl c804tlrr (by decide +kernel) c804tlrl_closed c804tlrr_closed
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1745291228) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trll_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trll.values = true := by
  decide +kernel
theorem c804trlr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trlr.values = true := by
  decide +kernel
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009989054) c804trll c804trlr (by decide +kernel) c804trll_closed c804trlr_closed
theorem c804trrl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trrl.values = true := by
  decide +kernel
theorem c804trrr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trrr.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853949937759) c804trrl c804trrr (by decide +kernel) c804trrl_closed c804trrr_closed
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32186240450) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32148527597) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 14126704677
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc320ffbffef3f40c133f403c00c3c30f0f0c32
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 15406704677
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0f40c1c304cc100f303c00c3030f0c3c01
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc3ff3f83fef3f4c3233fb3fe
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 21806704677
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc8fffd0c0c80ffd0cff4f3fd0fff4f0fd0030430fd0cff000303c0c0003c0fff003fd
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf3fffc3fc33fffcffc30ff3fffbf03f03ff803fe0cff8f3fe0fff8f0ff
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 23086704677
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc320ff80c100c3c3000f0cfd
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 254704677
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c80fe0ff80c100c3c3000f0cfd
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 638704677
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4003c030f000c13fcc0f3f0000c0f0303f0c0fff0
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f030fcc803fe0fff430320f0c80ffe
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 830704677
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ff4c320ff80c100c3c3000f0cfd
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 1278704677
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc320ff80c100c3c3000f0cfd
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 1285112677
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf30c8cc133f4c0e030703c03f3c3000c303000f30c1
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 1288312677
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33f4c32303b001030403c00c3c3003f30c1
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 1301112677
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3230380fc00c3c3000f00c1
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 1310712677
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc32303800f03f00c100c3c3000f0cfd
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 1317112677
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3230f80fc00c3c3000f00c1
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 1320312677
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3070fcf0040c100f303c00c3030f0c00fc
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc32f304cfdf3f4c3e
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 1323512677
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3e30cbc320f3ccfd03070c103f0030f0c003cc3f3cfd
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 1333112677
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3230f80fc00c3c3000f00c1
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 1339512677
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffc0304cfd03f0cfc00c3c3000f03fc
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 1342712677
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3230f80cf03f00c100c3c3000f0cfd
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 2817912677
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc32030c00f03f40c100f403c00c3c300004cfd
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 3073912677
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3cc3233f43fd0cc803c0304cf000c3c303fc00fd
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 3137912677
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd0f3f400fd030f000c10c3f4f3f03ffc0fc30000c0f0303fcc0003c
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf03c0c03c303f0c3f320000c303203ff43ffd0f0c80c03
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 3457912677
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c3203f70fd33f40c1c30403c00c3c30c00703d
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 3845112677
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3203380c100c3c3000f0cfd
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 3861112677
noncomputable def c828tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x63aaeaa86266eabaaa0002006eaa8626601baaa2699806eaa800080001231899800048c0000000060089380001809a4e0000602699800048c
noncomputable def c828tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1334800389d000157558c4000000320100003755844044800389d0018eab9351899baae4d4001801b9351899806e4d49a6601b9352699baae4d4
noncomputable def c828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652606491304) c828tll c828tlr
noncomputable def c828trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc4d5d59ba4cd357566e933480039ba031237566e93348dd59ba01120000e0933480003824cd237563340c4d5d58cd4cd357563340c480039ba
noncomputable def c828trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1899bab15279a66eac549d89980715279a6601c549c0063ab152703155755d1933555d57464cd4000dd180c50dd57464cd43755d180020071527
noncomputable def c828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18522060614) c828trl c828trr
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52762073293) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aea8dd5755c01b80018000), (unpackWindows 8 3 5 0x9a66c4cc0062669031202240020000), c828t⟩
theorem c828tll_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tll.values = true := by
  decide +kernel
theorem c828tlr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tlr.values = true := by
  decide +kernel
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652606491304) c828tll c828tlr (by decide +kernel) c828tll_closed c828tlr_closed
theorem c828trl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trl.values = true := by
  decide +kernel
theorem c828trr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trr.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18522060614) c828trl c828trr (by decide +kernel) c828trl_closed c828trr_closed
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52762073293) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 3877112677
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fef0c80fe0f3fcfdc304cfd30f0030f0c003c0304c32
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 3880312677
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c3030f0c303c
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3c0fe33f4c3200f80cf
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 3883512677
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3cc3233f7cfd0304030f0c003cc307c32
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 3893112677
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3fe3ff80fe30c8c3e33f83c10ff00c100f0030f0c03f003f0cfd
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 3899512677
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c133f4cfc00c3c3000f0ffc
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffefffbcfef0f80fe33f83fe
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 5185912677
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0304cfd00c3c3000f0c32
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 5249912677
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc32000c00f00040c100c3c3000f0cfd
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 5505912677
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0304cfd00c3c3000f0c32
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 5569912677
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc32000c00f00040c100c3c3000f0cfd
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 5633912677
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f00c103f4cf000c0c30f0c0ff0
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c00300c8c320cc83c3
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 5889912677
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3c0cf0f3c03333f4c32003f0c130040c100f0030c0c3c30c0f0cc1
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 5953912677
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf0304cfd00c3c3000f0c32
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 6209912677
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf0304cfd00c3c3000f0c32
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 6273912677
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3230f00c100c3c3000f30c1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfc3c8033003f0cf
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 7688312677
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c9c80039d4ccd400008073350eac7c000083ab12f333b0eac4bc2272000e750002000048c9aa000012308938000180000000006026a20000180824e00006000000eac790
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x801d589e6a800756274e6600014380448075cb29d9201d72c9399d58fb2901120000e080448003a9d0001563c80733500038115412000ea755048000382
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ab00018000), (unpackWindows 11 3 5 0x164e489ce6764e6735433354ec9541202240020000), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 7701112677
noncomputable def c844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3ff000f3f3000c3c300cc3cf0
noncomputable def c844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7cfc0cf0f3cfcf3ffc
noncomputable def c844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c844tll c844tlr
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fccef03bf0eff38ff233cbcf23ccbffd30cbc32fccbff2
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tll_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tll.values = true := by
  decide +kernel
theorem c844tlr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tlr.values = true := by
  decide +kernel
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c844tll c844tlr (by decide +kernel) c844tll_closed c844tlr_closed
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 7704312677
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d33f4c3df3f3ffc0307c3d
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f32fff4c32f0cbf32
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffc3bcceff38ccf
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 7710712677
noncomputable def c846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7ffc3cf3f3cf3f00c1
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c846tll c846tlr
noncomputable def c846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e3fcbff2f038cf2f0c8f32fccbcf2
noncomputable def c846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0fff38c0ff03ff0f
noncomputable def c846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c846trl c846trr
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tll.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tlr.values = true := by
  decide +kernel
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846trl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846trl.values = true := by
  decide +kernel
theorem c846trr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846trr.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c846trl c846trr (by decide +kernel) c846trl_closed c846trr_closed
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 7717112677
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40c133f7cfc3cf3f3cfff3c3cffc003cfcc0030f0c0330f3c033c
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8ff233cbcf23ccbffd30cbc32fccbff2
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 7720312677
noncomputable def c848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf33f3cf00f00f3cf3cf0ff30ffcc0f030000c3c03003cc0003c
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c307f0c13c007f00100307ccfc3f3f0f0fcffcf3c0fcfc3f3fcfc
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c848tll c848tlr
noncomputable def c848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcb33f2ff3f43032cc0c83cfdcf3f430fd3cf07f3c1cc3f4fcfd
noncomputable def c848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fc3cf0cf3f33cfcfcfbff3efcfcb303efc0f803cf
noncomputable def c848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c848trl c848trr
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c848t⟩
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tll.values = true := by
  decide +kernel
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848trl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848trl.values = true := by
  decide +kernel
theorem c848trr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848trr.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c848trl c848trr (by decide +kernel) c848trl_closed c848trr_closed
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 7723512677
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40c133f7cfc3cf3f3cfff3c3cffc003cfcc0030f0c0330f3c033c
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8ff233cbcf23ccbffd30cbc32fccbff2
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 7733112677
noncomputable def c850tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff000f3f3000c3c300cc3cf0
noncomputable def c850tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc0307cfc3cf3f3c33f0ffc
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c850tll c850tlr
noncomputable def c850trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc323ff7ffd30c8f32
noncomputable def c850trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fcfeffcbc3efcfbffe
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tll.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tlr.values = true := by
  decide +kernel
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850trl.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850trr.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 7736312677
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40c133f7cfc3cf3f3cfff3c3cffc003cfcc0030f0c0330f3c033c
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8ff233cbcf23ccbffd30cbc32fccbff2
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 7739512677
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc003cf0f3f3000c3c300cc3cf0
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0304cfdf3f4ffcfcf0cfcf3f3ffc
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fcbf3230cbc323cc8cf2
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3c3fefcf8cfef3f8ffe
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 7742712677
noncomputable def c853tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff000f3f3000c3c300cc3cf0
noncomputable def c853tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ffc3cf3f3cf3f00c1
noncomputable def c853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c853tll c853tlr
noncomputable def c853trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf3230cbc323cc8cf2
noncomputable def c853trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccffcfbcfefffbccf
noncomputable def c853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c853trl c853trr
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853tll_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tll.values = true := by
  decide +kernel
theorem c853tlr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tlr.values = true := by
  decide +kernel
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c853tll c853tlr (by decide +kernel) c853tll_closed c853tlr_closed
theorem c853trl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853trl.values = true := by
  decide +kernel
theorem c853trr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853trr.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c853trl c853trr (by decide +kernel) c853trl_closed c853trr_closed
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 8965112677
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0301c3f303c03f03fccfc30f00fc3c3000c303003c003c
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf3338c323038fce3f043c1cf070c13c040c13304cfd
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 8974712677
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc073f01cc004c3fc0c0040f01300f0c3f0000f0f030000c0c03000fc003fc
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cc3cfcc33b30320c338c00fcc3f73fc10c3f40fc10c30730c10ff043032
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 8981112677
noncomputable def c856tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x74d905a472eb364169000700705a472ea01c1692aba80705a400080001231cba800048c000000006008938000180aa4e0000602aba800048c
noncomputable def c856tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x74ef3bb072eb3bceec00074d93bb072eb364eec2abacd93bb0001c01ceec1cba8073bb0001d3bc1691cbacef05a4aaeb3bc1692aba8073bb0
noncomputable def c856tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936362567076) c856tlll c856tllr
noncomputable def c856tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3201000039b1c440074ef34dc72eb3bcd372abacef34dc001d364d371cbacd934dc001c01cd371cba80734dcaaea01cd372abacd934dc
noncomputable def c856tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d56c9b27540e58e6c9d55d5639b27540e5b26c9d5000039ddce400032777395d52000e674000326c739000179b1ce40005e77739
noncomputable def c856tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387843485) c856tlrl c856tlrr
noncomputable def c856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936364022704) c856tll c856tlr
noncomputable def c856trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe58003ac25d56000eb09755de779d501120000e0975480003820396c9de755755b2779d55d5779b27540e58e779d55d5639de7540e5de779d5
noncomputable def c856trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe5de77ac25d5779deb097558e77ac20396c9deb09755b277ac2039779b2b09755de6cac25d5639b2b080e5b26cac25d56c9b2b080e58e77ac2
noncomputable def c856trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61621062338) c856trll c856trlr
noncomputable def c856trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe4b27784e5d52c9de139754de6c84e039239de1397548e7784e0392c9b2139754b26c84e5d52000e1380e48e6c84e5d5239b21380e4de6c84e
noncomputable def c856trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaeb3bcd8beabacd9362f001d3bcd8bdcbacef362faaea01cd89c0074d9362f5d5379de138002007362772ea01cd89dcbacd9362f
noncomputable def c856trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61436557390) c856trrl c856trrr
noncomputable def c856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61337516110) c856trl c856trr
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61704948181) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x179dd93b8e779de7364c039de6c64d839b00018000), (unpackWindows 9 3 5 0x557572ea003975581cb5d5202240020000), c856t⟩
theorem c856tlll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlll.values = true := by
  decide +kernel
theorem c856tllr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tllr.values = true := by
  decide +kernel
theorem c856tll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936362567076) c856tlll c856tllr (by decide +kernel) c856tlll_closed c856tllr_closed
theorem c856tlrl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlrl.values = true := by
  decide +kernel
theorem c856tlrr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlrr.values = true := by
  decide +kernel
theorem c856tlr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387843485) c856tlrl c856tlrr (by decide +kernel) c856tlrl_closed c856tlrr_closed
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936364022704) c856tll c856tlr (by decide +kernel) c856tll_closed c856tlr_closed
theorem c856trll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trll.values = true := by
  decide +kernel
theorem c856trlr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trlr.values = true := by
  decide +kernel
theorem c856trl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61621062338) c856trll c856trlr (by decide +kernel) c856trll_closed c856trlr_closed
theorem c856trrl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trrl.values = true := by
  decide +kernel
theorem c856trrr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trrr.values = true := by
  decide +kernel
theorem c856trr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61436557390) c856trrl c856trrr (by decide +kernel) c856trrl_closed c856trrr_closed
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61337516110) c856trl c856trr (by decide +kernel) c856trl_closed c856trr_closed
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61704948181) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
