import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c5494M : Machine 4 := unpackMachine4 16670703497
noncomputable def c5494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001b6dca063dc80778ec7f73b6de3b23dcedb78ec000e000de50003edb779400000000601eb380001808f720000601fdc80778ec
noncomputable def c5494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xefedf6dbe5cc7b7db6f95fdcb6fb6c58f72dbedb1731e8003be5000edbedaf5fdc8efb6c500017db6e740778077dad000e3bedaf63dc8efb6c5
noncomputable def c5494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027973594013) c5494tll c5494tlr
noncomputable def c5494trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xefab6fb936cc6adbee4db31e8000ca23bea3bee4db31a8efb93600000194e0800036e538201dfb6df7d7b98edb7df53bd60000e0b31a800040e
noncomputable def c5494trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xee637db6b7fb98df72ed7ee62000eb7c077df6dadf01de000163fb988008ed7cc7a3bef328efeb6fbccacc7adbef328077df72ed7
noncomputable def c5494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030405209290) c5494trl c5494trr
noncomputable def c5494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4095386025461) c5494tl c5494tr
noncomputable def c5494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xdbec77dedb700ef7db40018000), (unpackWindows 9 3 5 0x663d3bfb1ee5fdcf73101de77ac0038000), c5494t⟩
theorem c5494tll_closed : every (GhostNGram.checkLocal c5494M c5494S 2) c5494tll.values = true := by
  decide +kernel
theorem c5494tlr_closed : every (GhostNGram.checkLocal c5494M c5494S 2) c5494tlr.values = true := by
  decide +kernel
theorem c5494tl_closed : every (GhostNGram.checkLocal c5494M c5494S 2) c5494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027973594013) c5494tll c5494tlr (by decide +kernel) c5494tll_closed c5494tlr_closed
theorem c5494trl_closed : every (GhostNGram.checkLocal c5494M c5494S 2) c5494trl.values = true := by
  decide +kernel
theorem c5494trr_closed : every (GhostNGram.checkLocal c5494M c5494S 2) c5494trr.values = true := by
  decide +kernel
theorem c5494tr_closed : every (GhostNGram.checkLocal c5494M c5494S 2) c5494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030405209290) c5494trl c5494trr (by decide +kernel) c5494trl_closed c5494trr_closed
theorem c5494t_closed : every (GhostNGram.checkLocal c5494M c5494S 2) c5494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4095386025461) c5494tl c5494tr (by decide +kernel) c5494tl_closed c5494tr_closed
noncomputable def c5494 : VerifiedNonhalting4 := ⟨c5494M,
  GhostNGram.check_neverHalts c5494M c5494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5494t_closed)⟩
noncomputable def c5495M : Machine 4 := unpackMachine4 16677103497
noncomputable def c5495tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f59edb98ec8d67b6e63b235980778ec7d6601e63b235980798ec000e000de50003edb779400000000601eb380001808d520000601f5980778ec
noncomputable def c5495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23598f3b6c57d66dcedb140038efb6bd000edcedaf5f598f3b6c500019db6e7671a8003ca50001b6dca04ef58003b9d00017db6e740778077dad
noncomputable def c5495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c5495tll c5495tlr
noncomputable def c5495trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xefa8efb9b69c6a3bee6d800000653820000db94e0a71a800048e01dfb6e7756b38edb9dd53beb9db733671ae76dccdace201e7754ef58000382
noncomputable def c5495trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xace39db6b9c077e76dadface2000eb9eb38df6dae701de000163eb388003adf9c6a3cee6d8efab73b9b69c6adcee6d8077df6dadf
noncomputable def c5495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029331728822) c5495trl c5495trr
noncomputable def c5495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429264574149) c5495tl c5495tr
noncomputable def c5495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdcec79d8efbdb7201e76db8077cedb7db40018000), (unpackWindows 9 3 5 0x4e353beb1acdf59d67101de77ac0038000), c5495t⟩
theorem c5495tll_closed : every (GhostNGram.checkLocal c5495M c5495S 2) c5495tll.values = true := by
  decide +kernel
theorem c5495tlr_closed : every (GhostNGram.checkLocal c5495M c5495S 2) c5495tlr.values = true := by
  decide +kernel
theorem c5495tl_closed : every (GhostNGram.checkLocal c5495M c5495S 2) c5495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c5495tll c5495tlr (by decide +kernel) c5495tll_closed c5495tlr_closed
theorem c5495trl_closed : every (GhostNGram.checkLocal c5495M c5495S 2) c5495trl.values = true := by
  decide +kernel
theorem c5495trr_closed : every (GhostNGram.checkLocal c5495M c5495S 2) c5495trr.values = true := by
  decide +kernel
theorem c5495tr_closed : every (GhostNGram.checkLocal c5495M c5495S 2) c5495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029331728822) c5495trl c5495trr (by decide +kernel) c5495trl_closed c5495trr_closed
theorem c5495t_closed : every (GhostNGram.checkLocal c5495M c5495S 2) c5495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429264574149) c5495tl c5495tr (by decide +kernel) c5495tl_closed c5495tr_closed
noncomputable def c5495 : VerifiedNonhalting4 := ⟨c5495M,
  GhostNGram.check_neverHalts c5495M c5495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5495t_closed)⟩
noncomputable def c5496M : Machine 4 := unpackMachine4 16680303497
noncomputable def c5496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff43f1f0f4cfd3ff3c3100c3c3033f00f1
noncomputable def c5496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff0f8cfefff7c320fcbcfe
noncomputable def c5496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5496tl c5496tr
noncomputable def c5496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5496t⟩
theorem c5496tl_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496tl.values = true := by
  decide +kernel
theorem c5496tr_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496tr.values = true := by
  decide +kernel
theorem c5496t_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5496tl c5496tr (by decide +kernel) c5496tl_closed c5496tr_closed
noncomputable def c5496 : VerifiedNonhalting4 := ⟨c5496M,
  GhostNGram.check_neverHalts c5496M c5496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5496t_closed)⟩
noncomputable def c5497M : Machine 4 := unpackMachine4 16683503497
noncomputable def c5497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f4ffc00c3c3033f00f1
noncomputable def c5497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3ffc3efff7c320fcbcfe
noncomputable def c5497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5497tl c5497tr
noncomputable def c5497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5497t⟩
theorem c5497tl_closed : every (GhostNGram.checkLocal c5497M c5497S 1) c5497tl.values = true := by
  decide +kernel
theorem c5497tr_closed : every (GhostNGram.checkLocal c5497M c5497S 1) c5497tr.values = true := by
  decide +kernel
theorem c5497t_closed : every (GhostNGram.checkLocal c5497M c5497S 1) c5497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5497tl c5497tr (by decide +kernel) c5497tl_closed c5497tr_closed
noncomputable def c5497 : VerifiedNonhalting4 := ⟨c5497M,
  GhostNGram.check_neverHalts c5497M c5497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5497t_closed)⟩
noncomputable def c5498M : Machine 4 := unpackMachine4 16686703497
noncomputable def c5498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4eeb99d00015bae6740005d732813b52000e6762f4800399d000e000da50003dd7369400000000601a9380001807a4e00006000000003281
noncomputable def c5498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c5f3bd6f14ed8deb7abd8be37adeaf4076cef5bc5000f7add6d4ed88e77abd6c5e01cee95f178073ba5000e39dd6d62f88e77abd
noncomputable def c5498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810075557) c5498tll c5498tlr
noncomputable def c5498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22f880037ce8be239ddf580002e653823b6239ddeb8ed8deb77ae3b520000e0a2f4800038201db5bd6f15b17d6f5bc57c5f5bd6f140000065382
noncomputable def c5498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c5f5bd637db17cef58df7c5f3bd637db17d6f58df01db5bae33db1780738df01da000123df17800048f01db3bae33df1780738df
noncomputable def c5498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403267737558) c5498trl c5498trr
noncomputable def c5498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136694807493) c5498tl c5498tr
noncomputable def c5498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5b8e77adeb3bd6eb98073add73bac0018000), (unpackWindows 9 3 5 0x45f13b62f8bdb1780ed8bd276a40038000), c5498t⟩
theorem c5498tll_closed : every (GhostNGram.checkLocal c5498M c5498S 2) c5498tll.values = true := by
  decide +kernel
theorem c5498tlr_closed : every (GhostNGram.checkLocal c5498M c5498S 2) c5498tlr.values = true := by
  decide +kernel
theorem c5498tl_closed : every (GhostNGram.checkLocal c5498M c5498S 2) c5498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810075557) c5498tll c5498tlr (by decide +kernel) c5498tll_closed c5498tlr_closed
theorem c5498trl_closed : every (GhostNGram.checkLocal c5498M c5498S 2) c5498trl.values = true := by
  decide +kernel
theorem c5498trr_closed : every (GhostNGram.checkLocal c5498M c5498S 2) c5498trr.values = true := by
  decide +kernel
theorem c5498tr_closed : every (GhostNGram.checkLocal c5498M c5498S 2) c5498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403267737558) c5498trl c5498trr (by decide +kernel) c5498trl_closed c5498trr_closed
theorem c5498t_closed : every (GhostNGram.checkLocal c5498M c5498S 2) c5498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136694807493) c5498tl c5498tr (by decide +kernel) c5498tl_closed c5498tr_closed
noncomputable def c5498 : VerifiedNonhalting4 := ⟨c5498M,
  GhostNGram.check_neverHalts c5498M c5498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5498t_closed)⟩
noncomputable def c5499M : Machine 4 := unpackMachine4 16693103497
noncomputable def c5499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f10fc4cfdf3f0ffc00c3c3033f3ffc
noncomputable def c5499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcff0fcbc3e3ff7ffdf0cbcfe
noncomputable def c5499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5499tl c5499tr
noncomputable def c5499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5499t⟩
theorem c5499tl_closed : every (GhostNGram.checkLocal c5499M c5499S 1) c5499tl.values = true := by
  decide +kernel
theorem c5499tr_closed : every (GhostNGram.checkLocal c5499M c5499S 1) c5499tr.values = true := by
  decide +kernel
theorem c5499t_closed : every (GhostNGram.checkLocal c5499M c5499S 1) c5499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5499tl c5499tr (by decide +kernel) c5499tl_closed c5499tr_closed
noncomputable def c5499 : VerifiedNonhalting4 := ⟨c5499M,
  GhostNGram.check_neverHalts c5499M c5499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5499t_closed)⟩
noncomputable def c5500M : Machine 4 := unpackMachine4 16696303497
noncomputable def c5500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f4ffc00c3c3033f00f1
noncomputable def c5500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3ffc3efff7c320fcbcfe
noncomputable def c5500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5500tl c5500tr
noncomputable def c5500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5500t⟩
theorem c5500tl_closed : every (GhostNGram.checkLocal c5500M c5500S 1) c5500tl.values = true := by
  decide +kernel
theorem c5500tr_closed : every (GhostNGram.checkLocal c5500M c5500S 1) c5500tr.values = true := by
  decide +kernel
theorem c5500t_closed : every (GhostNGram.checkLocal c5500M c5500S 1) c5500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5500tl c5500tr (by decide +kernel) c5500tl_closed c5500tr_closed
noncomputable def c5500 : VerifiedNonhalting4 := ⟨c5500M,
  GhostNGram.check_neverHalts c5500M c5500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5500t_closed)⟩
noncomputable def c5501M : Machine 4 := unpackMachine4 16699503497
noncomputable def c5501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd3ff00f100c3c3033f03f1
noncomputable def c5501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c5501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5501tl c5501tr
noncomputable def c5501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5501t⟩
theorem c5501tl_closed : every (GhostNGram.checkLocal c5501M c5501S 1) c5501tl.values = true := by
  decide +kernel
theorem c5501tr_closed : every (GhostNGram.checkLocal c5501M c5501S 1) c5501tr.values = true := by
  decide +kernel
theorem c5501t_closed : every (GhostNGram.checkLocal c5501M c5501S 1) c5501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5501tl c5501tr (by decide +kernel) c5501tl_closed c5501tr_closed
noncomputable def c5501 : VerifiedNonhalting4 := ⟨c5501M,
  GhostNGram.check_neverHalts c5501M c5501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5501t_closed)⟩
noncomputable def c5502M : Machine 4 := unpackMachine4 16702703497
noncomputable def c5502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3ff00f100c3c3033f03f1
noncomputable def c5502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff3fbffef0c83f2f0fbc3f
noncomputable def c5502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5502tl c5502tr
noncomputable def c5502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5502t⟩
theorem c5502tl_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502tl.values = true := by
  decide +kernel
theorem c5502tr_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502tr.values = true := by
  decide +kernel
theorem c5502t_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5502tl c5502tr (by decide +kernel) c5502tl_closed c5502tr_closed
noncomputable def c5502 : VerifiedNonhalting4 := ⟨c5502M,
  GhostNGram.check_neverHalts c5502M c5502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5502t_closed)⟩
noncomputable def c5503M : Machine 4 := unpackMachine4 16645111497
noncomputable def c5503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdc3f0cfc00c3c3003f3cfc
noncomputable def c5503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcfceff38c3fffc83ce0fcb3f23fcb3ce
noncomputable def c5503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5503tl c5503tr
noncomputable def c5503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5503t⟩
theorem c5503tl_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503tl.values = true := by
  decide +kernel
theorem c5503tr_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503tr.values = true := by
  decide +kernel
theorem c5503t_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5503tl c5503tr (by decide +kernel) c5503tl_closed c5503tr_closed
noncomputable def c5503 : VerifiedNonhalting4 := ⟨c5503M,
  GhostNGram.check_neverHalts c5503M c5503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5503t_closed)⟩
noncomputable def c5504M : Machine 4 := unpackMachine4 16648311497
noncomputable def c5504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f7cfc00c3c3033f00f1
noncomputable def c5504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcfceff3bff2f0c83f23fc83ce
noncomputable def c5504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5504tl c5504tr
noncomputable def c5504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5504t⟩
theorem c5504tl_closed : every (GhostNGram.checkLocal c5504M c5504S 1) c5504tl.values = true := by
  decide +kernel
theorem c5504tr_closed : every (GhostNGram.checkLocal c5504M c5504S 1) c5504tr.values = true := by
  decide +kernel
theorem c5504t_closed : every (GhostNGram.checkLocal c5504M c5504S 1) c5504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5504tl c5504tr (by decide +kernel) c5504tl_closed c5504tr_closed
noncomputable def c5504 : VerifiedNonhalting4 := ⟨c5504M,
  GhostNGram.check_neverHalts c5504M c5504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5504t_closed)⟩
noncomputable def c5505M : Machine 4 := unpackMachine4 16651511497
noncomputable def c5505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7cfc03c7c3000c0c3033f30f1
noncomputable def c5505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c5505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5505tl c5505tr
noncomputable def c5505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5505t⟩
theorem c5505tl_closed : every (GhostNGram.checkLocal c5505M c5505S 1) c5505tl.values = true := by
  decide +kernel
theorem c5505tr_closed : every (GhostNGram.checkLocal c5505M c5505S 1) c5505tr.values = true := by
  decide +kernel
theorem c5505t_closed : every (GhostNGram.checkLocal c5505M c5505S 1) c5505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5505tl c5505tr (by decide +kernel) c5505tl_closed c5505tr_closed
noncomputable def c5505 : VerifiedNonhalting4 := ⟨c5505M,
  GhostNGram.check_neverHalts c5505M c5505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5505t_closed)⟩
noncomputable def c5506M : Machine 4 := unpackMachine4 16667511497
noncomputable def c5506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd238d6374ef4d6358dd0000000ca04ed4800389d00018556274003c70aac87a6e01c6b80003800369400000000601a938000180000f8555f11e9bc6b1ae0
noncomputable def c5506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da000123c077c70a4d73bd358e2ea80038e38536000f58e14f80768071c2601df1ac7098000615238200000194e080002ab138200011c2a478ef48e38baa
noncomputable def c5506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019115209602) c5506tl c5506tr
noncomputable def c5506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1c0e38ac6a38d70aac6b100e31c280018000), (unpackWindows 6 3 5 0x7780ed3bd276a40038000), c5506t⟩
theorem c5506tl_closed : every (GhostNGram.checkLocal c5506M c5506S 2) c5506tl.values = true := by
  decide +kernel
theorem c5506tr_closed : every (GhostNGram.checkLocal c5506M c5506S 2) c5506tr.values = true := by
  decide +kernel
theorem c5506t_closed : every (GhostNGram.checkLocal c5506M c5506S 2) c5506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019115209602) c5506tl c5506tr (by decide +kernel) c5506tl_closed c5506tr_closed
noncomputable def c5506 : VerifiedNonhalting4 := ⟨c5506M,
  GhostNGram.check_neverHalts c5506M c5506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5506t_closed)⟩
noncomputable def c5507M : Machine 4 := unpackMachine4 16670711497
noncomputable def c5507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc8f0fdfc3f7f0323c3f3f0fc000c3f0300c3f000f1
noncomputable def c5507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3ffcf38f03ffcfc833ce3cf3bf03f
noncomputable def c5507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c5507tl c5507tr
noncomputable def c5507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5507t⟩
theorem c5507tl_closed : every (GhostNGram.checkLocal c5507M c5507S 2) c5507tl.values = true := by
  decide +kernel
theorem c5507tr_closed : every (GhostNGram.checkLocal c5507M c5507S 2) c5507tr.values = true := by
  decide +kernel
theorem c5507t_closed : every (GhostNGram.checkLocal c5507M c5507S 2) c5507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c5507tl c5507tr (by decide +kernel) c5507tl_closed c5507tr_closed
noncomputable def c5507 : VerifiedNonhalting4 := ⟨c5507M,
  GhostNGram.check_neverHalts c5507M c5507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5507t_closed)⟩
noncomputable def c5508M : Machine 4 := unpackMachine4 16677111497
noncomputable def c5508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c83f23ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c5508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5508t⟩
theorem c5508t_closed : every (GhostNGram.checkLocal c5508M c5508S 1) c5508t.values = true := by
  decide +kernel
noncomputable def c5508 : VerifiedNonhalting4 := ⟨c5508M,
  GhostNGram.check_neverHalts c5508M c5508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5508t_closed)⟩
noncomputable def c5509M : Machine 4 := unpackMachine4 16680311497
noncomputable def c5509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3f0fc83fe3ff8cfdf3f4cfc00c3c3003c7c32
noncomputable def c5509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5509t⟩
theorem c5509t_closed : every (GhostNGram.checkLocal c5509M c5509S 1) c5509t.values = true := by
  decide +kernel
noncomputable def c5509 : VerifiedNonhalting4 := ⟨c5509M,
  GhostNGram.check_neverHalts c5509M c5509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5509t_closed)⟩
noncomputable def c5510M : Machine 4 := unpackMachine4 16683511497
noncomputable def c5510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffef3fbc3e33f83fef0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5510t⟩
theorem c5510t_closed : every (GhostNGram.checkLocal c5510M c5510S 1) c5510t.values = true := by
  decide +kernel
noncomputable def c5510 : VerifiedNonhalting4 := ⟨c5510M,
  GhostNGram.check_neverHalts c5510M c5510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5510t_closed)⟩
noncomputable def c5511M : Machine 4 := unpackMachine4 16693111497
noncomputable def c5511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc7cfc0ff03f000c3c3033f0ffc
noncomputable def c5511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ff8ffe0fcbc3ef3fbffe
noncomputable def c5511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5511tl c5511tr
noncomputable def c5511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5511t⟩
theorem c5511tl_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511tl.values = true := by
  decide +kernel
theorem c5511tr_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511tr.values = true := by
  decide +kernel
theorem c5511t_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5511tl c5511tr (by decide +kernel) c5511tl_closed c5511tr_closed
noncomputable def c5511 : VerifiedNonhalting4 := ⟨c5511M,
  GhostNGram.check_neverHalts c5511M c5511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5511t_closed)⟩
noncomputable def c5512M : Machine 4 := unpackMachine4 16696311497
noncomputable def c5512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3ff00f100c3c3033f03f1
noncomputable def c5512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fef0c83f2f0f8ffe
noncomputable def c5512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5512tl c5512tr
noncomputable def c5512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5512t⟩
theorem c5512tl_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512tl.values = true := by
  decide +kernel
theorem c5512tr_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512tr.values = true := by
  decide +kernel
theorem c5512t_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5512tl c5512tr (by decide +kernel) c5512tl_closed c5512tr_closed
noncomputable def c5512 : VerifiedNonhalting4 := ⟨c5512M,
  GhostNGram.check_neverHalts c5512M c5512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5512t_closed)⟩
noncomputable def c5513M : Machine 4 := unpackMachine4 16699511497
noncomputable def c5513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfdf0c8ffc00c3c3033f00f1
noncomputable def c5513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe33fbcfe0ffbffe
noncomputable def c5513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5513tl c5513tr
noncomputable def c5513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5513t⟩
theorem c5513tl_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513tl.values = true := by
  decide +kernel
theorem c5513tr_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513tr.values = true := by
  decide +kernel
theorem c5513t_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5513tl c5513tr (by decide +kernel) c5513tl_closed c5513tr_closed
noncomputable def c5513 : VerifiedNonhalting4 := ⟨c5513M,
  GhostNGram.check_neverHalts c5513M c5513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5513t_closed)⟩
noncomputable def c5514M : Machine 4 := unpackMachine4 16702711497
noncomputable def c5514t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf03f3cffbf3fe03ffc03f2fc3f7f032003c40030fc0c030fc3c3f433fe
noncomputable def c5514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5514t⟩
theorem c5514t_closed : every (GhostNGram.checkLocal c5514M c5514S 2) c5514t.values = true := by
  decide +kernel
noncomputable def c5514 : VerifiedNonhalting4 := ⟨c5514M,
  GhostNGram.check_neverHalts c5514M c5514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5514t_closed)⟩
noncomputable def c5515M : Machine 4 := unpackMachine4 16654719497
noncomputable def c5515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f4c32f3f00f100c3c3033f30f1
noncomputable def c5515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff33b03f3fcbff2333bc3f
noncomputable def c5515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5515tl c5515tr
noncomputable def c5515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5515t⟩
theorem c5515tl_closed : every (GhostNGram.checkLocal c5515M c5515S 1) c5515tl.values = true := by
  decide +kernel
theorem c5515tr_closed : every (GhostNGram.checkLocal c5515M c5515S 1) c5515tr.values = true := by
  decide +kernel
theorem c5515t_closed : every (GhostNGram.checkLocal c5515M c5515S 1) c5515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5515tl c5515tr (by decide +kernel) c5515tl_closed c5515tr_closed
noncomputable def c5515 : VerifiedNonhalting4 := ⟨c5515M,
  GhostNGram.check_neverHalts c5515M c5515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5515t_closed)⟩
noncomputable def c5516M : Machine 4 := unpackMachine4 16680319497
noncomputable def c5516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f7c3100c3c3033f00f1
noncomputable def c5516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0f8cfef3f8cff
noncomputable def c5516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5516tl c5516tr
noncomputable def c5516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5516t⟩
theorem c5516tl_closed : every (GhostNGram.checkLocal c5516M c5516S 1) c5516tl.values = true := by
  decide +kernel
theorem c5516tr_closed : every (GhostNGram.checkLocal c5516M c5516S 1) c5516tr.values = true := by
  decide +kernel
theorem c5516t_closed : every (GhostNGram.checkLocal c5516M c5516S 1) c5516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5516tl c5516tr (by decide +kernel) c5516tl_closed c5516tr_closed
noncomputable def c5516 : VerifiedNonhalting4 := ⟨c5516M,
  GhostNGram.check_neverHalts c5516M c5516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5516t_closed)⟩
noncomputable def c5517M : Machine 4 := unpackMachine4 16683519497
noncomputable def c5517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3fbc3e33fbc3ff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5517t⟩
theorem c5517t_closed : every (GhostNGram.checkLocal c5517M c5517S 1) c5517t.values = true := by
  decide +kernel
noncomputable def c5517 : VerifiedNonhalting4 := ⟨c5517M,
  GhostNGram.check_neverHalts c5517M c5517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5517t_closed)⟩
noncomputable def c5518M : Machine 4 := unpackMachine4 16686719497
noncomputable def c5518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83fff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5518t⟩
theorem c5518t_closed : every (GhostNGram.checkLocal c5518M c5518S 1) c5518t.values = true := by
  decide +kernel
noncomputable def c5518 : VerifiedNonhalting4 := ⟨c5518M,
  GhostNGram.check_neverHalts c5518M c5518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5518t_closed)⟩
noncomputable def c5519M : Machine 4 := unpackMachine4 16693119497
noncomputable def c5519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfdf3f03fc00c3c3033f0ffc
noncomputable def c5519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3fbc3f0fcbc3e33f8cff
noncomputable def c5519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5519tl c5519tr
noncomputable def c5519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5519t⟩
theorem c5519tl_closed : every (GhostNGram.checkLocal c5519M c5519S 1) c5519tl.values = true := by
  decide +kernel
theorem c5519tr_closed : every (GhostNGram.checkLocal c5519M c5519S 1) c5519tr.values = true := by
  decide +kernel
theorem c5519t_closed : every (GhostNGram.checkLocal c5519M c5519S 1) c5519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5519tl c5519tr (by decide +kernel) c5519tl_closed c5519tr_closed
noncomputable def c5519 : VerifiedNonhalting4 := ⟨c5519M,
  GhostNGram.check_neverHalts c5519M c5519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5519t_closed)⟩
noncomputable def c5520M : Machine 4 := unpackMachine4 16699519497
noncomputable def c5520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcfdf0c83f23ff00f100c3c3033f0cfd
noncomputable def c5520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffef3f83fe3ffbc3f
noncomputable def c5520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5520tl c5520tr
noncomputable def c5520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5520t⟩
theorem c5520tl_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520tl.values = true := by
  decide +kernel
theorem c5520tr_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520tr.values = true := by
  decide +kernel
theorem c5520t_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5520tl c5520tr (by decide +kernel) c5520tl_closed c5520tr_closed
noncomputable def c5520 : VerifiedNonhalting4 := ⟨c5520M,
  GhostNGram.check_neverHalts c5520M c5520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5520t_closed)⟩
noncomputable def c5521M : Machine 4 := unpackMachine4 16702719497
noncomputable def c5521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83fff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5521t⟩
theorem c5521t_closed : every (GhostNGram.checkLocal c5521M c5521S 1) c5521t.values = true := by
  decide +kernel
noncomputable def c5521 : VerifiedNonhalting4 := ⟨c5521M,
  GhostNGram.check_neverHalts c5521M c5521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5521t_closed)⟩
noncomputable def c5522M : Machine 4 := unpackMachine4 18004967497
noncomputable def c5522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f1f03f3ff3c303f030fccfcf3cf3c0fcf00f3c000c3c03033cf0ff3c
noncomputable def c5522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303f3c0fcf3c30cf0f33c3fcf0ff3ce3c00f33ce00fc833ce3cf3bf003
noncomputable def c5522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c5522tl c5522tr
noncomputable def c5522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c5522t⟩
theorem c5522tl_closed : every (GhostNGram.checkLocal c5522M c5522S 2) c5522tl.values = true := by
  decide +kernel
theorem c5522tr_closed : every (GhostNGram.checkLocal c5522M c5522S 2) c5522tr.values = true := by
  decide +kernel
theorem c5522t_closed : every (GhostNGram.checkLocal c5522M c5522S 2) c5522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c5522tl c5522tr (by decide +kernel) c5522tl_closed c5522tr_closed
noncomputable def c5522 : VerifiedNonhalting4 := ⟨c5522M,
  GhostNGram.check_neverHalts c5522M c5522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5522t_closed)⟩
noncomputable def c5523M : Machine 4 := unpackMachine4 18036967497
noncomputable def c5523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7ffc03c4cf133f03fc00c30300fc0ffc
noncomputable def c5523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc030fc83fe3ffbc3f
noncomputable def c5523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5523tl c5523tr
noncomputable def c5523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5523t⟩
theorem c5523tl_closed : every (GhostNGram.checkLocal c5523M c5523S 1) c5523tl.values = true := by
  decide +kernel
theorem c5523tr_closed : every (GhostNGram.checkLocal c5523M c5523S 1) c5523tr.values = true := by
  decide +kernel
theorem c5523t_closed : every (GhostNGram.checkLocal c5523M c5523S 1) c5523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5523tl c5523tr (by decide +kernel) c5523tl_closed c5523tr_closed
noncomputable def c5523 : VerifiedNonhalting4 := ⟨c5523M,
  GhostNGram.check_neverHalts c5523M c5523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5523t_closed)⟩
noncomputable def c5524M : Machine 4 := unpackMachine4 18049767497
noncomputable def c5524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcf20fcbc03c0c40f100c3c3c33f0cf2
noncomputable def c5524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5524t⟩
theorem c5524t_closed : every (GhostNGram.checkLocal c5524M c5524S 1) c5524t.values = true := by
  decide +kernel
noncomputable def c5524 : VerifiedNonhalting4 := ⟨c5524M,
  GhostNGram.check_neverHalts c5524M c5524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5524t_closed)⟩
noncomputable def c5525M : Machine 4 := unpackMachine4 18113775497
noncomputable def c5525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c4cfc00c0c3000f3cfc
noncomputable def c5525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc03f00cff2c0c83f2cfcbff2
noncomputable def c5525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5525tl c5525tr
noncomputable def c5525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5525t⟩
theorem c5525tl_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525tl.values = true := by
  decide +kernel
theorem c5525tr_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525tr.values = true := by
  decide +kernel
theorem c5525t_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5525tl c5525tr (by decide +kernel) c5525tl_closed c5525tr_closed
noncomputable def c5525 : VerifiedNonhalting4 := ⟨c5525M,
  GhostNGram.check_neverHalts c5525M c5525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5525t_closed)⟩
noncomputable def c5526M : Machine 4 := unpackMachine4 18113783497
noncomputable def c5526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c5526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c5526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5526tl c5526tr
noncomputable def c5526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5526t⟩
theorem c5526tl_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526tl.values = true := by
  decide +kernel
theorem c5526tr_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526tr.values = true := by
  decide +kernel
theorem c5526t_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5526tl c5526tr (by decide +kernel) c5526tl_closed c5526tr_closed
noncomputable def c5526 : VerifiedNonhalting4 := ⟨c5526M,
  GhostNGram.check_neverHalts c5526M c5526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5526t_closed)⟩
noncomputable def c5527M : Machine 4 := unpackMachine4 18113799497
noncomputable def c5527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337cfc00c0c3033f00f1
noncomputable def c5527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0300ffff20fcb3f23fc8c03
noncomputable def c5527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5527tl c5527tr
noncomputable def c5527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5527t⟩
theorem c5527tl_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527tl.values = true := by
  decide +kernel
theorem c5527tr_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527tr.values = true := by
  decide +kernel
theorem c5527t_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5527tl c5527tr (by decide +kernel) c5527tl_closed c5527tr_closed
noncomputable def c5527 : VerifiedNonhalting4 := ⟨c5527M,
  GhostNGram.check_neverHalts c5527M c5527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5527t_closed)⟩
noncomputable def c5528M : Machine 4 := unpackMachine4 18113839497
noncomputable def c5528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb0f103370cd33f3cfc00c0c3030f00f1
noncomputable def c5528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff3033c0ff03ffcbc030fcb3f23fc8303
noncomputable def c5528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5528tl c5528tr
noncomputable def c5528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5528t⟩
theorem c5528tl_closed : every (GhostNGram.checkLocal c5528M c5528S 1) c5528tl.values = true := by
  decide +kernel
theorem c5528tr_closed : every (GhostNGram.checkLocal c5528M c5528S 1) c5528tr.values = true := by
  decide +kernel
theorem c5528t_closed : every (GhostNGram.checkLocal c5528M c5528S 1) c5528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5528tl c5528tr (by decide +kernel) c5528tl_closed c5528tr_closed
noncomputable def c5528 : VerifiedNonhalting4 := ⟨c5528M,
  GhostNGram.check_neverHalts c5528M c5528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5528t_closed)⟩
noncomputable def c5529M : Machine 4 := unpackMachine4 18113855497
noncomputable def c5529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff2f00f3f2c0c83f23fc80fd03c70f133f003030c0c3cf3f30fd
noncomputable def c5529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5529t⟩
theorem c5529t_closed : every (GhostNGram.checkLocal c5529M c5529S 1) c5529t.values = true := by
  decide +kernel
noncomputable def c5529 : VerifiedNonhalting4 := ⟨c5529M,
  GhostNGram.check_neverHalts c5529M c5529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5529t_closed)⟩
noncomputable def c5530M : Machine 4 := unpackMachine4 18113879497
noncomputable def c5530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fcff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c5530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5530t⟩
theorem c5530t_closed : every (GhostNGram.checkLocal c5530M c5530S 1) c5530t.values = true := by
  decide +kernel
noncomputable def c5530 : VerifiedNonhalting4 := ⟨c5530M,
  GhostNGram.check_neverHalts c5530M c5530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5530t_closed)⟩
noncomputable def c5531M : Machine 4 := unpackMachine4 18113895497
noncomputable def c5531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd3fff400f13fff3fffcf03f430fc03ff0f3f0000c33030fcfc03ffc
noncomputable def c5531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffff3ff0cffcf3ff0fffff03f3c3fff003f00c803f23c0fff0ff
noncomputable def c5531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c5531tl c5531tr
noncomputable def c5531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c5531t⟩
theorem c5531tl_closed : every (GhostNGram.checkLocal c5531M c5531S 2) c5531tl.values = true := by
  decide +kernel
theorem c5531tr_closed : every (GhostNGram.checkLocal c5531M c5531S 2) c5531tr.values = true := by
  decide +kernel
theorem c5531t_closed : every (GhostNGram.checkLocal c5531M c5531S 2) c5531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c5531tl c5531tr (by decide +kernel) c5531tl_closed c5531tr_closed
noncomputable def c5531 : VerifiedNonhalting4 := ⟨c5531M,
  GhostNGram.check_neverHalts c5531M c5531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5531t_closed)⟩
noncomputable def c5532M : Machine 4 := unpackMachine4 18113911497
noncomputable def c5532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fffcbc03cfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c5532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5532t⟩
theorem c5532t_closed : every (GhostNGram.checkLocal c5532M c5532S 1) c5532t.values = true := by
  decide +kernel
noncomputable def c5532 : VerifiedNonhalting4 := ⟨c5532M,
  GhostNGram.check_neverHalts c5532M c5532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5532t_closed)⟩
noncomputable def c5533M : Machine 4 := unpackMachine4 18369815497
noncomputable def c5533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fc3f23037c0d300ccfc03c4c3c00c003cf0f000d
noncomputable def c5533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5533t⟩
theorem c5533t_closed : every (GhostNGram.checkLocal c5533M c5533S 1) c5533t.values = true := by
  decide +kernel
noncomputable def c5533 : VerifiedNonhalting4 := ⟨c5533M,
  GhostNGram.check_neverHalts c5533M c5533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5533t_closed)⟩
noncomputable def c5534M : Machine 4 := unpackMachine4 18369823497
noncomputable def c5534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3ff0340f20fc80f10034cfc00c0c3c00c4c0d
noncomputable def c5534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5534t⟩
theorem c5534t_closed : every (GhostNGram.checkLocal c5534M c5534S 1) c5534t.values = true := by
  decide +kernel
noncomputable def c5534 : VerifiedNonhalting4 := ⟨c5534M,
  GhostNGram.check_neverHalts c5534M c5534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5534t_closed)⟩
noncomputable def c5535M : Machine 4 := unpackMachine4 18369839497
noncomputable def c5535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc030fc8003f00fc0d0034c0d00c403030f0cfc03c40f2
noncomputable def c5535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5535t⟩
theorem c5535t_closed : every (GhostNGram.checkLocal c5535M c5535S 1) c5535t.values = true := by
  decide +kernel
noncomputable def c5535 : VerifiedNonhalting4 := ⟨c5535M,
  GhostNGram.check_neverHalts c5535M c5535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5535t_closed)⟩
noncomputable def c5536M : Machine 4 := unpackMachine4 18369895497
noncomputable def c5536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc3d0fcbc03f3f00f100c00fc33f0c3d
noncomputable def c5536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5536t⟩
theorem c5536t_closed : every (GhostNGram.checkLocal c5536M c5536S 1) c5536t.values = true := by
  decide +kernel
noncomputable def c5536 : VerifiedNonhalting4 := ⟨c5536M,
  GhostNGram.check_neverHalts c5536M c5536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5536t_closed)⟩
noncomputable def c5537M : Machine 4 := unpackMachine4 18369903497
noncomputable def c5537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40f100c0cfc3ff03f1
noncomputable def c5537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f20ff4ffdfff7c03
noncomputable def c5537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5537tl c5537tr
noncomputable def c5537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5537t⟩
theorem c5537tl_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537tl.values = true := by
  decide +kernel
theorem c5537tr_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537tr.values = true := by
  decide +kernel
theorem c5537t_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5537tl c5537tr (by decide +kernel) c5537tl_closed c5537tr_closed
noncomputable def c5537 : VerifiedNonhalting4 := ⟨c5537M,
  GhostNGram.check_neverHalts c5537M c5537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5537t_closed)⟩
noncomputable def c5538M : Machine 4 := unpackMachine4 18369919497
noncomputable def c5538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3d0fc80f100c0cfc30f7c03
noncomputable def c5538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5538t⟩
theorem c5538t_closed : every (GhostNGram.checkLocal c5538M c5538S 1) c5538t.values = true := by
  decide +kernel
noncomputable def c5538 : VerifiedNonhalting4 := ⟨c5538M,
  GhostNGram.check_neverHalts c5538M c5538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5538t_closed)⟩
noncomputable def c5539M : Machine 4 := unpackMachine4 18452967497
noncomputable def c5539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0ffc0e0038c0e300ccfc03c4c3c00c003cf0f03f2
noncomputable def c5539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5539t⟩
theorem c5539t_closed : every (GhostNGram.checkLocal c5539M c5539S 1) c5539t.values = true := by
  decide +kernel
noncomputable def c5539 : VerifiedNonhalting4 := ⟨c5539M,
  GhostNGram.check_neverHalts c5539M c5539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5539t_closed)⟩
noncomputable def c5540M : Machine 4 := unpackMachine4 18484967497
noncomputable def c5540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3ef0fbc03f3f00f100c00fc33f03f2
noncomputable def c5540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5540t⟩
theorem c5540t_closed : every (GhostNGram.checkLocal c5540M c5540S 1) c5540t.values = true := by
  decide +kernel
noncomputable def c5540 : VerifiedNonhalting4 := ⟨c5540M,
  GhostNGram.check_neverHalts c5540M c5540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5540t_closed)⟩
noncomputable def c5541M : Machine 4 := unpackMachine4 18494567497
noncomputable def c5541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fcc3ef0f80f100c0cfc0fcbc03
noncomputable def c5541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5541t⟩
theorem c5541t_closed : every (GhostNGram.checkLocal c5541M c5541S 1) c5541t.values = true := by
  decide +kernel
noncomputable def c5541 : VerifiedNonhalting4 := ⟨c5541M,
  GhostNGram.check_neverHalts c5541M c5541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5541t_closed)⟩
noncomputable def c5542M : Machine 4 := unpackMachine4 18625815497
noncomputable def c5542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf30fc8ccdf337c3333f0f3cfcf3c3c00c3c300cf00f1
noncomputable def c5542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5542t⟩
theorem c5542t_closed : every (GhostNGram.checkLocal c5542M c5542S 1) c5542t.values = true := by
  decide +kernel
noncomputable def c5542 : VerifiedNonhalting4 := ⟨c5542M,
  GhostNGram.check_neverHalts c5542M c5542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5542t_closed)⟩
noncomputable def c5543M : Machine 4 := unpackMachine4 18625823497
noncomputable def c5543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c5543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5543tll c5543tlr
noncomputable def c5543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c5543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c5543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5543trl c5543trr
noncomputable def c5543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5543tl c5543tr
noncomputable def c5543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5543t⟩
theorem c5543tll_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543tll.values = true := by
  decide +kernel
theorem c5543tlr_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543tlr.values = true := by
  decide +kernel
theorem c5543tl_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5543tll c5543tlr (by decide +kernel) c5543tll_closed c5543tlr_closed
theorem c5543trl_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543trl.values = true := by
  decide +kernel
theorem c5543trr_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543trr.values = true := by
  decide +kernel
theorem c5543tr_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5543trl c5543trr (by decide +kernel) c5543trl_closed c5543trr_closed
theorem c5543t_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5543tl c5543tr (by decide +kernel) c5543tl_closed c5543tr_closed
noncomputable def c5543 : VerifiedNonhalting4 := ⟨c5543M,
  GhostNGram.check_neverHalts c5543M c5543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5543t_closed)⟩
noncomputable def c5544M : Machine 4 := unpackMachine4 18625895497
noncomputable def c5544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfcfd0fcbc3f03c4ffcfff0cfc00c3c300ff0cfd
noncomputable def c5544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5544t⟩
theorem c5544t_closed : every (GhostNGram.checkLocal c5544M c5544S 1) c5544t.values = true := by
  decide +kernel
noncomputable def c5544 : VerifiedNonhalting4 := ⟨c5544M,
  GhostNGram.check_neverHalts c5544M c5544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5544t_closed)⟩
noncomputable def c5545M : Machine 4 := unpackMachine4 18625903497
noncomputable def c5545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3f23ff7ffdf0cfcfd0fc4cfd3ff0030f0c0cfc03c43fd
noncomputable def c5545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5545t⟩
theorem c5545t_closed : every (GhostNGram.checkLocal c5545M c5545S 1) c5545t.values = true := by
  decide +kernel
noncomputable def c5545 : VerifiedNonhalting4 := ⟨c5545M,
  GhostNGram.check_neverHalts c5545M c5545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5545t_closed)⟩
noncomputable def c5546M : Machine 4 := unpackMachine4 18692967497
noncomputable def c5546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc33f0cccce3fcbff2f3383f203c70f1f3f0030c0f0cfcf0c73f2
noncomputable def c5546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5546t⟩
theorem c5546t_closed : every (GhostNGram.checkLocal c5546M c5546S 1) c5546t.values = true := by
  decide +kernel
noncomputable def c5546 : VerifiedNonhalting4 := ⟨c5546M,
  GhostNGram.check_neverHalts c5546M c5546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5546t_closed)⟩
noncomputable def c5547M : Machine 4 := unpackMachine4 18702567497
noncomputable def c5547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc33c0ffcceffc8cce30cf3f2c3c43f2f0c403033f3cfc03c4ff2
noncomputable def c5547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5547t⟩
theorem c5547t_closed : every (GhostNGram.checkLocal c5547M c5547S 1) c5547t.values = true := by
  decide +kernel
noncomputable def c5547 : VerifiedNonhalting4 := ⟨c5547M,
  GhostNGram.check_neverHalts c5547M c5547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5547t_closed)⟩
noncomputable def c5548M : Machine 4 := unpackMachine4 18724967497
noncomputable def c5548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc33f0c40f100c3c3c33f03f2
noncomputable def c5548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5548t⟩
theorem c5548t_closed : every (GhostNGram.checkLocal c5548M c5548S 1) c5548t.values = true := by
  decide +kernel
noncomputable def c5548 : VerifiedNonhalting4 := ⟨c5548M,
  GhostNGram.check_neverHalts c5548M c5548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5548t_closed)⟩
noncomputable def c5549M : Machine 4 := unpackMachine4 18734567497
noncomputable def c5549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfef0cc0f100c0cfcf0c43f2
noncomputable def c5549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5549t⟩
theorem c5549t_closed : every (GhostNGram.checkLocal c5549M c5549S 1) c5549t.values = true := by
  decide +kernel
noncomputable def c5549 : VerifiedNonhalting4 := ⟨c5549M,
  GhostNGram.check_neverHalts c5549M c5549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5549t_closed)⟩
noncomputable def c5550M : Machine 4 := unpackMachine4 18740967497
noncomputable def c5550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cccfef3fbc3f03c7ffcf0c43fc00c0cfc3ff03f2
noncomputable def c5550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5550t⟩
theorem c5550t_closed : every (GhostNGram.checkLocal c5550M c5550S 1) c5550t.values = true := by
  decide +kernel
noncomputable def c5550 : VerifiedNonhalting4 := ⟨c5550M,
  GhostNGram.check_neverHalts c5550M c5550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5550t_closed)⟩
noncomputable def c5551M : Machine 4 := unpackMachine4 18747367497
noncomputable def c5551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcfffff83fe3ffbc3333f80f10fc8ffc00c0cfcf0c7cfe
noncomputable def c5551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5551t⟩
theorem c5551t_closed : every (GhostNGram.checkLocal c5551M c5551S 1) c5551t.values = true := by
  decide +kernel
noncomputable def c5551 : VerifiedNonhalting4 := ⟨c5551M,
  GhostNGram.check_neverHalts c5551M c5551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5551t_closed)⟩
noncomputable def c5552M : Machine 4 := unpackMachine4 18750567497
noncomputable def c5552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f83f233fbc3100c0cfc03c7c33
noncomputable def c5552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5552t⟩
theorem c5552t_closed : every (GhostNGram.checkLocal c5552M c5552S 1) c5552t.values = true := by
  decide +kernel
noncomputable def c5552 : VerifiedNonhalting4 := ⟨c5552M,
  GhostNGram.check_neverHalts c5552M c5552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5552t_closed)⟩
noncomputable def c5553M : Machine 4 := unpackMachine4 18753775497
noncomputable def c5553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4cfc00c3c30c0f3cfc
noncomputable def c5553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc33f0ccff2f0c83f2cfcbff2
noncomputable def c5553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5553tl c5553tr
noncomputable def c5553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5553t⟩
theorem c5553tl_closed : every (GhostNGram.checkLocal c5553M c5553S 1) c5553tl.values = true := by
  decide +kernel
theorem c5553tr_closed : every (GhostNGram.checkLocal c5553M c5553S 1) c5553tr.values = true := by
  decide +kernel
theorem c5553t_closed : every (GhostNGram.checkLocal c5553M c5553S 1) c5553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5553tl c5553tr (by decide +kernel) c5553tl_closed c5553tr_closed
noncomputable def c5553 : VerifiedNonhalting4 := ⟨c5553M,
  GhostNGram.check_neverHalts c5553M c5553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5553t_closed)⟩
noncomputable def c5554M : Machine 4 := unpackMachine4 18753783497
noncomputable def c5554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f0cc3f2f0c80f2c3cb3f2
noncomputable def c5554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5554tl c5554tr
noncomputable def c5554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5554t⟩
theorem c5554tl_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554tl.values = true := by
  decide +kernel
theorem c5554tr_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554tr.values = true := by
  decide +kernel
theorem c5554t_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5554tl c5554tr (by decide +kernel) c5554tl_closed c5554tr_closed
noncomputable def c5554 : VerifiedNonhalting4 := ⟨c5554M,
  GhostNGram.check_neverHalts c5554M c5554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5554t_closed)⟩
noncomputable def c5555M : Machine 4 := unpackMachine4 18753799497
noncomputable def c5555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337cfc00c3c3033f00f1
noncomputable def c5555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc33c0ffff20fcb3f23fc8c33
noncomputable def c5555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5555tl c5555tr
noncomputable def c5555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5555t⟩
theorem c5555tl_closed : every (GhostNGram.checkLocal c5555M c5555S 1) c5555tl.values = true := by
  decide +kernel
theorem c5555tr_closed : every (GhostNGram.checkLocal c5555M c5555S 1) c5555tr.values = true := by
  decide +kernel
theorem c5555t_closed : every (GhostNGram.checkLocal c5555M c5555S 1) c5555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5555tl c5555tr (by decide +kernel) c5555tl_closed c5555tr_closed
noncomputable def c5555 : VerifiedNonhalting4 := ⟨c5555M,
  GhostNGram.check_neverHalts c5555M c5555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5555t_closed)⟩
noncomputable def c5556M : Machine 4 := unpackMachine4 18753823497
noncomputable def c5556tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d6788da381f5980768e07d6768da380003e196794000000006016938000180000e000de50003e996794
noncomputable def c5556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bd601db0940005b0cb1d00018d32c7400069962817d671b623a0000000328100018658a05eb48003b1d
noncomputable def c5556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154344319208) c5556tll c5556tlr
noncomputable def c5556trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7ad20000e08077da36c5501df88db154efac6d1b4d000f1b618f4003db1a63d3bea3b46d34efadb11b4d
noncomputable def c5556trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1df8d32b6c077800058f01df6c32b6cefadb1a9b20000cb14e08efa8ed89b23beb1b626c8ef58000483
noncomputable def c5556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c5556trl c5556trr
noncomputable def c5556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32093605165) c5556tl c5556tr
noncomputable def c5556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x16c6a36c0ed8c46d68db4cb619600ed6c463688ed1c6996c300018000), (unpackWindows 6 3 5 0xefa80ef3bd6f5a40038000), c5556t⟩
theorem c5556tll_closed : every (GhostNGram.checkLocal c5556M c5556S 2) c5556tll.values = true := by
  decide +kernel
theorem c5556tlr_closed : every (GhostNGram.checkLocal c5556M c5556S 2) c5556tlr.values = true := by
  decide +kernel
theorem c5556tl_closed : every (GhostNGram.checkLocal c5556M c5556S 2) c5556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154344319208) c5556tll c5556tlr (by decide +kernel) c5556tll_closed c5556tlr_closed
theorem c5556trl_closed : every (GhostNGram.checkLocal c5556M c5556S 2) c5556trl.values = true := by
  decide +kernel
theorem c5556trr_closed : every (GhostNGram.checkLocal c5556M c5556S 2) c5556trr.values = true := by
  decide +kernel
theorem c5556tr_closed : every (GhostNGram.checkLocal c5556M c5556S 2) c5556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c5556trl c5556trr (by decide +kernel) c5556trl_closed c5556trr_closed
theorem c5556t_closed : every (GhostNGram.checkLocal c5556M c5556S 2) c5556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32093605165) c5556tl c5556tr (by decide +kernel) c5556tl_closed c5556tr_closed
noncomputable def c5556 : VerifiedNonhalting4 := ⟨c5556M,
  GhostNGram.check_neverHalts c5556M c5556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5556t_closed)⟩
noncomputable def c5557M : Machine 4 := unpackMachine4 18753855497
noncomputable def c5557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c5557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5557t⟩
theorem c5557t_closed : every (GhostNGram.checkLocal c5557M c5557S 1) c5557t.values = true := by
  decide +kernel
noncomputable def c5557 : VerifiedNonhalting4 := ⟨c5557M,
  GhostNGram.check_neverHalts c5557M c5557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5557t_closed)⟩
noncomputable def c5558M : Machine 4 := unpackMachine4 18753879497
noncomputable def c5558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fcbc3303c4cfd00c3c3033f3cfd
noncomputable def c5558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5558t⟩
theorem c5558t_closed : every (GhostNGram.checkLocal c5558M c5558S 1) c5558t.values = true := by
  decide +kernel
noncomputable def c5558 : VerifiedNonhalting4 := ⟨c5558M,
  GhostNGram.check_neverHalts c5558M c5558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5558t_closed)⟩
noncomputable def c5559M : Machine 4 := unpackMachine4 18753895497
noncomputable def c5559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fcbcfdf0cbc3303c4ffcfff0cfc00c3c300ff0cfd
noncomputable def c5559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5559t⟩
theorem c5559t_closed : every (GhostNGram.checkLocal c5559M c5559S 1) c5559t.values = true := by
  decide +kernel
noncomputable def c5559 : VerifiedNonhalting4 := ⟨c5559M,
  GhostNGram.check_neverHalts c5559M c5559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5559t_closed)⟩
noncomputable def c5560M : Machine 4 := unpackMachine4 18753903497
noncomputable def c5560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43f133f4ffc00c3c3033f00f1
noncomputable def c5560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f23ff7ffdf0cbc33
noncomputable def c5560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5560tl c5560tr
noncomputable def c5560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5560t⟩
theorem c5560tl_closed : every (GhostNGram.checkLocal c5560M c5560S 1) c5560tl.values = true := by
  decide +kernel
theorem c5560tr_closed : every (GhostNGram.checkLocal c5560M c5560S 1) c5560tr.values = true := by
  decide +kernel
theorem c5560t_closed : every (GhostNGram.checkLocal c5560M c5560S 1) c5560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5560tl c5560tr (by decide +kernel) c5560tl_closed c5560tr_closed
noncomputable def c5560 : VerifiedNonhalting4 := ⟨c5560M,
  GhostNGram.check_neverHalts c5560M c5560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5560t_closed)⟩
noncomputable def c5561M : Machine 4 := unpackMachine4 18753919497
noncomputable def c5561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5561t⟩
theorem c5561t_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561t.values = true := by
  decide +kernel
noncomputable def c5561 : VerifiedNonhalting4 := ⟨c5561M,
  GhostNGram.check_neverHalts c5561M c5561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5561t_closed)⟩
noncomputable def c5562M : Machine 4 := unpackMachine4 19009815497
noncomputable def c5562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd03c4ccdf337f3c33f033c00c03303cf0ffc
noncomputable def c5562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf30fcbc33fcccff3
noncomputable def c5562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5562tl c5562tr
noncomputable def c5562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5562t⟩
theorem c5562tl_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562tl.values = true := by
  decide +kernel
theorem c5562tr_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562tr.values = true := by
  decide +kernel
theorem c5562t_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5562tl c5562tr (by decide +kernel) c5562tl_closed c5562tr_closed
noncomputable def c5562 : VerifiedNonhalting4 := ⟨c5562M,
  GhostNGram.check_neverHalts c5562M c5562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5562t_closed)⟩
noncomputable def c5563M : Machine 4 := unpackMachine4 19009823497
noncomputable def c5563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c34ffc00c4f3c00c0c3c33f00f1
noncomputable def c5563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcfc3f2f0cffcdf334fcd03cbf33
noncomputable def c5563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5563tl c5563tr
noncomputable def c5563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5563t⟩
theorem c5563tl_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563tl.values = true := by
  decide +kernel
theorem c5563tr_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563tr.values = true := by
  decide +kernel
theorem c5563t_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5563tl c5563tr (by decide +kernel) c5563tl_closed c5563tr_closed
noncomputable def c5563 : VerifiedNonhalting4 := ⟨c5563M,
  GhostNGram.check_neverHalts c5563M c5563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5563t_closed)⟩
noncomputable def c5564M : Machine 4 := unpackMachine4 19009839497
noncomputable def c5564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f0cc3cd3f37fcd03c4ccd00c0cfc3ff3ccd
noncomputable def c5564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3f3fcfff3fccccf3f3cfc3f
noncomputable def c5564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c5564tl c5564tr
noncomputable def c5564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5564t⟩
theorem c5564tl_closed : every (GhostNGram.checkLocal c5564M c5564S 1) c5564tl.values = true := by
  decide +kernel
theorem c5564tr_closed : every (GhostNGram.checkLocal c5564M c5564S 1) c5564tr.values = true := by
  decide +kernel
theorem c5564t_closed : every (GhostNGram.checkLocal c5564M c5564S 1) c5564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c5564tl c5564tr (by decide +kernel) c5564tl_closed c5564tr_closed
noncomputable def c5564 : VerifiedNonhalting4 := ⟨c5564M,
  GhostNGram.check_neverHalts c5564M c5564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5564t_closed)⟩
noncomputable def c5565M : Machine 4 := unpackMachine4 19009895497
noncomputable def c5565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f3f43f2f0ffffc03c43fc00c0cfc3ff0cfd
noncomputable def c5565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5565t⟩
theorem c5565t_closed : every (GhostNGram.checkLocal c5565M c5565S 1) c5565t.values = true := by
  decide +kernel
noncomputable def c5565 : VerifiedNonhalting4 := ⟨c5565M,
  GhostNGram.check_neverHalts c5565M c5565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5565t_closed)⟩
noncomputable def c5566M : Machine 4 := unpackMachine4 19009903497
noncomputable def c5566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffdfff7c33f3f43f133f4ffc00c0cfc03c43fd
noncomputable def c5566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5566t⟩
theorem c5566t_closed : every (GhostNGram.checkLocal c5566M c5566S 1) c5566t.values = true := by
  decide +kernel
noncomputable def c5566 : VerifiedNonhalting4 := ⟨c5566M,
  GhostNGram.check_neverHalts c5566M c5566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5566t_closed)⟩
noncomputable def c5567M : Machine 4 := unpackMachine4 19009919497
noncomputable def c5567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd0fc80f100c0cfc33f7c33
noncomputable def c5567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5567t⟩
theorem c5567t_closed : every (GhostNGram.checkLocal c5567M c5567S 1) c5567t.values = true := by
  decide +kernel
noncomputable def c5567 : VerifiedNonhalting4 := ⟨c5567M,
  GhostNGram.check_neverHalts c5567M c5567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5567t_closed)⟩
noncomputable def c5568M : Machine 4 := unpackMachine4 19092967497
noncomputable def c5568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383ce03c43f2333bf3c33f033c00c03303cf0ffc
noncomputable def c5568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf3ff3bc33fcccff3
noncomputable def c5568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c5568tl c5568tr
noncomputable def c5568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5568t⟩
theorem c5568tl_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568tl.values = true := by
  decide +kernel
theorem c5568tr_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568tr.values = true := by
  decide +kernel
theorem c5568t_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c5568tl c5568tr (by decide +kernel) c5568tl_closed c5568tr_closed
noncomputable def c5568 : VerifiedNonhalting4 := ⟨c5568M,
  GhostNGram.check_neverHalts c5568M c5568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5568t_closed)⟩
noncomputable def c5569M : Machine 4 := unpackMachine4 19124967497
noncomputable def c5569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3333fbcfef0ffffc03c43fc00c0cfc3ff03f2
noncomputable def c5569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5569t⟩
theorem c5569t_closed : every (GhostNGram.checkLocal c5569M c5569S 1) c5569t.values = true := by
  decide +kernel
noncomputable def c5569 : VerifiedNonhalting4 := ⟨c5569M,
  GhostNGram.check_neverHalts c5569M c5569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5569t_closed)⟩
noncomputable def c5570M : Machine 4 := unpackMachine4 20481767497
noncomputable def c5570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3f2f0fc03033f00f1
noncomputable def c5570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5570t⟩
theorem c5570t_closed : every (GhostNGram.checkLocal c5570M c5570S 1) c5570t.values = true := by
  decide +kernel
noncomputable def c5570 : VerifiedNonhalting4 := ⟨c5570M,
  GhostNGram.check_neverHalts c5570M c5570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5570t_closed)⟩
noncomputable def c5571M : Machine 4 := unpackMachine4 21889775497
noncomputable def c5571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc0c40f1c3c4cfc00c303cf0f3cfc
noncomputable def c5571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8c03f00f3f233cbcf20fc8ff2
noncomputable def c5571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5571tl c5571tr
noncomputable def c5571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5571t⟩
theorem c5571tl_closed : every (GhostNGram.checkLocal c5571M c5571S 1) c5571tl.values = true := by
  decide +kernel
theorem c5571tr_closed : every (GhostNGram.checkLocal c5571M c5571S 1) c5571tr.values = true := by
  decide +kernel
theorem c5571t_closed : every (GhostNGram.checkLocal c5571M c5571S 1) c5571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5571tl c5571tr (by decide +kernel) c5571tl_closed c5571tr_closed
noncomputable def c5571 : VerifiedNonhalting4 := ⟨c5571M,
  GhostNGram.check_neverHalts c5571M c5571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5571t_closed)⟩
noncomputable def c5572M : Machine 4 := unpackMachine4 21953775497
noncomputable def c5572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3f00f1c3c703c00c0c3000f0cfc
noncomputable def c5572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2300c3f23337ccdc0cb3f2
noncomputable def c5572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5572tl c5572tr
noncomputable def c5572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5572t⟩
theorem c5572tl_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572tl.values = true := by
  decide +kernel
theorem c5572tr_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572tr.values = true := by
  decide +kernel
theorem c5572t_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5572tl c5572tr (by decide +kernel) c5572tl_closed c5572tr_closed
noncomputable def c5572 : VerifiedNonhalting4 := ⟨c5572M,
  GhostNGram.check_neverHalts c5572M c5572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5572t_closed)⟩
noncomputable def c5573M : Machine 4 := unpackMachine4 22017775497
noncomputable def c5573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff003300fff2cfc8ff2000fccdc3c4ccdf3f0030c0f0cfc03c43f2
noncomputable def c5573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5573t⟩
theorem c5573t_closed : every (GhostNGram.checkLocal c5573M c5573S 1) c5573t.values = true := by
  decide +kernel
noncomputable def c5573 : VerifiedNonhalting4 := ⟨c5573M,
  GhostNGram.check_neverHalts c5573M c5573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5573t_closed)⟩
noncomputable def c5574M : Machine 4 := unpackMachine4 22209775497
noncomputable def c5574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff2300f3f2f3343f23fcb00dc3c400df3f0030c0f0cfc03c4ccd
noncomputable def c5574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5574t⟩
theorem c5574t_closed : every (GhostNGram.checkLocal c5574M c5574S 1) c5574t.values = true := by
  decide +kernel
noncomputable def c5574 : VerifiedNonhalting4 := ⟨c5574M,
  GhostNGram.check_neverHalts c5574M c5574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5574t_closed)⟩
noncomputable def c5575M : Machine 4 := unpackMachine4 22593775497
noncomputable def c5575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff230cf3f2f0c83f23fc8ccd03c70f133f0030f0c303cf3f3ccd
noncomputable def c5575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5575t⟩
theorem c5575t_closed : every (GhostNGram.checkLocal c5575M c5575S 1) c5575t.values = true := by
  decide +kernel
noncomputable def c5575 : VerifiedNonhalting4 := ⟨c5575M,
  GhostNGram.check_neverHalts c5575M c5575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5575t_closed)⟩
noncomputable def c5576M : Machine 4 := unpackMachine4 21953783497
noncomputable def c5576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d03340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c5576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ff3f23fcbff203cb0f23337ccdc0c83f2
noncomputable def c5576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5576tl c5576tr
noncomputable def c5576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5576t⟩
theorem c5576tl_closed : every (GhostNGram.checkLocal c5576M c5576S 1) c5576tl.values = true := by
  decide +kernel
theorem c5576tr_closed : every (GhostNGram.checkLocal c5576M c5576S 1) c5576tr.values = true := by
  decide +kernel
theorem c5576t_closed : every (GhostNGram.checkLocal c5576M c5576S 1) c5576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5576tl c5576tr (by decide +kernel) c5576tl_closed c5576tr_closed
noncomputable def c5576 : VerifiedNonhalting4 := ⟨c5576M,
  GhostNGram.check_neverHalts c5576M c5576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5576t_closed)⟩
noncomputable def c5577M : Machine 4 := unpackMachine4 22017783497
noncomputable def c5577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1c034ccdf3f003100c0c3c33f00f1
noncomputable def c5577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f000f003f00cff2c3c83f2cfcbff2
noncomputable def c5577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5577tl c5577tr
noncomputable def c5577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5577t⟩
theorem c5577tl_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577tl.values = true := by
  decide +kernel
theorem c5577tr_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577tr.values = true := by
  decide +kernel
theorem c5577t_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5577tl c5577tr (by decide +kernel) c5577tl_closed c5577tr_closed
noncomputable def c5577 : VerifiedNonhalting4 := ⟨c5577M,
  GhostNGram.check_neverHalts c5577M c5577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5577t_closed)⟩
noncomputable def c5578M : Machine 4 := unpackMachine4 22337783497
noncomputable def c5578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f1003700df3f003100c0c3c33f00f1
noncomputable def c5578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffff2f00cc3f0fcb3f2f3340f2c3c8ff2
noncomputable def c5578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5578tl c5578tr
noncomputable def c5578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5578t⟩
theorem c5578tl_closed : every (GhostNGram.checkLocal c5578M c5578S 1) c5578tl.values = true := by
  decide +kernel
theorem c5578tr_closed : every (GhostNGram.checkLocal c5578M c5578S 1) c5578tr.values = true := by
  decide +kernel
theorem c5578t_closed : every (GhostNGram.checkLocal c5578M c5578S 1) c5578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5578tl c5578tr (by decide +kernel) c5578tl_closed c5578tr_closed
noncomputable def c5578 : VerifiedNonhalting4 := ⟨c5578M,
  GhostNGram.check_neverHalts c5578M c5578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5578t_closed)⟩
noncomputable def c5579M : Machine 4 := unpackMachine4 22593783497
noncomputable def c5579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f0cc3f2f0c80f2c3cb3f2
noncomputable def c5579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5579tl c5579tr
noncomputable def c5579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5579t⟩
theorem c5579tl_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579tl.values = true := by
  decide +kernel
theorem c5579tr_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579tr.values = true := by
  decide +kernel
theorem c5579t_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5579tl c5579tr (by decide +kernel) c5579tl_closed c5579tr_closed
noncomputable def c5579 : VerifiedNonhalting4 := ⟨c5579M,
  GhostNGram.check_neverHalts c5579M c5579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5579t_closed)⟩
noncomputable def c5580M : Machine 4 := unpackMachine4 22977783497
noncomputable def c5580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd003700dc33403103c4cfc00c0c3cf3f30f1
noncomputable def c5580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc333fcbff2f0ff0f20fcbfcdcf34fcd03cb3f2
noncomputable def c5580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5580tl c5580tr
noncomputable def c5580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5580t⟩
theorem c5580tl_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580tl.values = true := by
  decide +kernel
theorem c5580tr_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580tr.values = true := by
  decide +kernel
theorem c5580t_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5580tl c5580tr (by decide +kernel) c5580tl_closed c5580tr_closed
noncomputable def c5580 : VerifiedNonhalting4 := ⟨c5580M,
  GhostNGram.check_neverHalts c5580M c5580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5580t_closed)⟩
noncomputable def c5581M : Machine 4 := unpackMachine4 21764991497
noncomputable def c5581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ef0fcff20fcb3f2ffcb0f13337cfc00c0cfc03c7ccd
noncomputable def c5581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5581t⟩
theorem c5581t_closed : every (GhostNGram.checkLocal c5581M c5581S 1) c5581t.values = true := by
  decide +kernel
noncomputable def c5581 : VerifiedNonhalting4 := ⟨c5581M,
  GhostNGram.check_neverHalts c5581M c5581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5581t_closed)⟩
noncomputable def c5582M : Machine 4 := unpackMachine4 21771391497
noncomputable def c5582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc337cfc00c0c3033f00f1
noncomputable def c5582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc00ec038ff200c83f2cfcbff2
noncomputable def c5582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5582tl c5582tr
noncomputable def c5582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5582t⟩
theorem c5582tl_closed : every (GhostNGram.checkLocal c5582M c5582S 1) c5582tl.values = true := by
  decide +kernel
theorem c5582tr_closed : every (GhostNGram.checkLocal c5582M c5582S 1) c5582tr.values = true := by
  decide +kernel
theorem c5582t_closed : every (GhostNGram.checkLocal c5582M c5582S 1) c5582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5582tl c5582tr (by decide +kernel) c5582tl_closed c5582tr_closed
noncomputable def c5582 : VerifiedNonhalting4 := ⟨c5582M,
  GhostNGram.check_neverHalts c5582M c5582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5582t_closed)⟩
noncomputable def c5583M : Machine 4 := unpackMachine4 21780991497
noncomputable def c5583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f2003b00e03c40cd00c0c3033f0ccd
noncomputable def c5583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5583t⟩
theorem c5583t_closed : every (GhostNGram.checkLocal c5583M c5583S 1) c5583t.values = true := by
  decide +kernel
noncomputable def c5583 : VerifiedNonhalting4 := ⟨c5583M,
  GhostNGram.check_neverHalts c5583M c5583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5583t_closed)⟩
noncomputable def c5584M : Machine 4 := unpackMachine4 21787391497
noncomputable def c5584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c83f2c0380f100c3c3033f0ccd
noncomputable def c5584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5584t⟩
theorem c5584t_closed : every (GhostNGram.checkLocal c5584M c5584S 1) c5584t.values = true := by
  decide +kernel
noncomputable def c5584 : VerifiedNonhalting4 := ⟨c5584M,
  GhostNGram.check_neverHalts c5584M c5584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5584t_closed)⟩
noncomputable def c5585M : Machine 4 := unpackMachine4 21796991497
noncomputable def c5585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337cfc00c0c3033f00f1
noncomputable def c5585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03ec0f8ff2f3343f2cfcbff2
noncomputable def c5585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5585tl c5585tr
noncomputable def c5585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5585t⟩
theorem c5585tl_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585tl.values = true := by
  decide +kernel
theorem c5585tr_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585tr.values = true := by
  decide +kernel
theorem c5585t_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5585tl c5585tr (by decide +kernel) c5585tl_closed c5585tr_closed
noncomputable def c5585 : VerifiedNonhalting4 := ⟨c5585M,
  GhostNGram.check_neverHalts c5585M c5585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5585t_closed)⟩
noncomputable def c5586M : Machine 4 := unpackMachine4 21800191497
noncomputable def c5586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33370f130340cdf3f0c3100c0c3033f00f1
noncomputable def c5586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff03e03fb0fe3fcbff2c0c83f2cfc803e
noncomputable def c5586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5586tl c5586tr
noncomputable def c5586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5586t⟩
theorem c5586tl_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586tl.values = true := by
  decide +kernel
theorem c5586tr_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586tr.values = true := by
  decide +kernel
theorem c5586t_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5586tl c5586tr (by decide +kernel) c5586tl_closed c5586tr_closed
noncomputable def c5586 : VerifiedNonhalting4 := ⟨c5586M,
  GhostNGram.check_neverHalts c5586M c5586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5586t_closed)⟩
noncomputable def c5587M : Machine 4 := unpackMachine4 21803391497
noncomputable def c5587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fffcb03ecfc8c320fc8ff233340f1c3c4cfc00c3c30f3f3ccd
noncomputable def c5587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5587t⟩
theorem c5587t_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587t.values = true := by
  decide +kernel
noncomputable def c5587 : VerifiedNonhalting4 := ⟨c5587M,
  GhostNGram.check_neverHalts c5587M c5587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5587t_closed)⟩
noncomputable def c5588M : Machine 4 := unpackMachine4 21812991497
noncomputable def c5588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc4ccd3fc0cfc00c0cf00fc0ffc
noncomputable def c5588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffcffbc3ff3ff0fe0fcb03e03f83fe
noncomputable def c5588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5588tl c5588tr
noncomputable def c5588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5588t⟩
theorem c5588tl_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588tl.values = true := by
  decide +kernel
theorem c5588tr_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588tr.values = true := by
  decide +kernel
theorem c5588t_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5588tl c5588tr (by decide +kernel) c5588tl_closed c5588tr_closed
noncomputable def c5588 : VerifiedNonhalting4 := ⟨c5588M,
  GhostNGram.check_neverHalts c5588M c5588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5588t_closed)⟩
noncomputable def c5589M : Machine 4 := unpackMachine4 21816191497
noncomputable def c5589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f13fc40f100c0cfc3ff0cf1
noncomputable def c5589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe0fcb03ec3fb3fe
noncomputable def c5589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5589tl c5589tr
noncomputable def c5589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5589t⟩
theorem c5589tl_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589tl.values = true := by
  decide +kernel
theorem c5589tr_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589tr.values = true := by
  decide +kernel
theorem c5589t_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5589tl c5589tr (by decide +kernel) c5589tl_closed c5589tr_closed
noncomputable def c5589 : VerifiedNonhalting4 := ⟨c5589M,
  GhostNGram.check_neverHalts c5589M c5589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5589t_closed)⟩
noncomputable def c5590M : Machine 4 := unpackMachine4 21764999497
noncomputable def c5590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f0fc83cec0fccf10334cfc00c00fc03c4ccd
noncomputable def c5590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5590t⟩
theorem c5590t_closed : every (GhostNGram.checkLocal c5590M c5590S 1) c5590t.values = true := by
  decide +kernel
noncomputable def c5590 : VerifiedNonhalting4 := ⟨c5590M,
  GhostNGram.check_neverHalts c5590M c5590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5590t_closed)⟩
noncomputable def c5591M : Machine 4 := unpackMachine4 21768199497
noncomputable def c5591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fc3f20f3803f33c40cd00c0cfc03c4ccd
noncomputable def c5591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5591t⟩
theorem c5591t_closed : every (GhostNGram.checkLocal c5591M c5591S 1) c5591t.values = true := by
  decide +kernel
noncomputable def c5591 : VerifiedNonhalting4 := ⟨c5591M,
  GhostNGram.check_neverHalts c5591M c5591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5591t_closed)⟩
noncomputable def c5592M : Machine 4 := unpackMachine4 21771399497
noncomputable def c5592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00ff03f03383f200383ce3334cf10334cfc00c0c3003c4032
noncomputable def c5592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5592t⟩
theorem c5592t_closed : every (GhostNGram.checkLocal c5592M c5592S 1) c5592t.values = true := by
  decide +kernel
noncomputable def c5592 : VerifiedNonhalting4 := ⟨c5592M,
  GhostNGram.check_neverHalts c5592M c5592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5592t_closed)⟩
noncomputable def c5593M : Machine 4 := unpackMachine4 21774599497
noncomputable def c5593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ff133340f100c0cfc3ff0cf1
noncomputable def c5593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ffcffc0ff0f3b03ff0ff0ff
noncomputable def c5593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5593tl c5593tr
noncomputable def c5593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5593t⟩
theorem c5593tl_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593tl.values = true := by
  decide +kernel
theorem c5593tr_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593tr.values = true := by
  decide +kernel
theorem c5593t_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5593tl c5593tr (by decide +kernel) c5593tl_closed c5593tr_closed
noncomputable def c5593 : VerifiedNonhalting4 := ⟨c5593M,
  GhostNGram.check_neverHalts c5593M c5593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5593t_closed)⟩
noncomputable def c5594M : Machine 4 := unpackMachine4 21780999497
noncomputable def c5594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33c4ff13334ffc00c033033f00f1
noncomputable def c5594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff33f0f3b03ff0fff3f
noncomputable def c5594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5594tl c5594tr
noncomputable def c5594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5594t⟩
theorem c5594tl_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594tl.values = true := by
  decide +kernel
theorem c5594tr_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594tr.values = true := by
  decide +kernel
theorem c5594t_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5594tl c5594tr (by decide +kernel) c5594tl_closed c5594tr_closed
noncomputable def c5594 : VerifiedNonhalting4 := ⟨c5594M,
  GhostNGram.check_neverHalts c5594M c5594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5594t_closed)⟩
noncomputable def c5595M : Machine 4 := unpackMachine4 21787399497
noncomputable def c5595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f34cf10fc4ff133f0ffc00c0cf03fc00f1
noncomputable def c5595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffff0fff3fc3ffc0ffc3f0cc83f20f380ff
noncomputable def c5595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5595tl c5595tr
noncomputable def c5595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5595t⟩
theorem c5595tl_closed : every (GhostNGram.checkLocal c5595M c5595S 1) c5595tl.values = true := by
  decide +kernel
theorem c5595tr_closed : every (GhostNGram.checkLocal c5595M c5595S 1) c5595tr.values = true := by
  decide +kernel
theorem c5595t_closed : every (GhostNGram.checkLocal c5595M c5595S 1) c5595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5595tl c5595tr (by decide +kernel) c5595tl_closed c5595tr_closed
noncomputable def c5595 : VerifiedNonhalting4 := ⟨c5595M,
  GhostNGram.check_neverHalts c5595M c5595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5595t_closed)⟩
noncomputable def c5596M : Machine 4 := unpackMachine4 21796999497
noncomputable def c5596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc83fec0fccf100c0cfc03c4ccd
noncomputable def c5596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5596t⟩
theorem c5596t_closed : every (GhostNGram.checkLocal c5596M c5596S 1) c5596t.values = true := by
  decide +kernel
noncomputable def c5596 : VerifiedNonhalting4 := ⟨c5596M,
  GhostNGram.check_neverHalts c5596M c5596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5596t_closed)⟩
noncomputable def c5597M : Machine 4 := unpackMachine4 21800199497
noncomputable def c5597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc83fec0fccf100c0cfc03c4ccd
noncomputable def c5597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5597t⟩
theorem c5597t_closed : every (GhostNGram.checkLocal c5597M c5597S 1) c5597t.values = true := by
  decide +kernel
noncomputable def c5597 : VerifiedNonhalting4 := ⟨c5597M,
  GhostNGram.check_neverHalts c5597M c5597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5597t_closed)⟩
noncomputable def c5598M : Machine 4 := unpackMachine4 21803399497
noncomputable def c5598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3c3033f0cf1
noncomputable def c5598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffec0fc3fef0f8cfef3f8ffe
noncomputable def c5598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5598tl c5598tr
noncomputable def c5598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5598t⟩
theorem c5598tl_closed : every (GhostNGram.checkLocal c5598M c5598S 1) c5598tl.values = true := by
  decide +kernel
theorem c5598tr_closed : every (GhostNGram.checkLocal c5598M c5598S 1) c5598tr.values = true := by
  decide +kernel
theorem c5598t_closed : every (GhostNGram.checkLocal c5598M c5598S 1) c5598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5598tl c5598tr (by decide +kernel) c5598tl_closed c5598tr_closed
noncomputable def c5598 : VerifiedNonhalting4 := ⟨c5598M,
  GhostNGram.check_neverHalts c5598M c5598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5598t_closed)⟩
noncomputable def c5599M : Machine 4 := unpackMachine4 21806599497
noncomputable def c5599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd0fc8ff133343cd03c4cf100c0cfc3ff03f1
noncomputable def c5599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0ffc3f03ffcff
noncomputable def c5599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c5599tl c5599tr
noncomputable def c5599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5599t⟩
theorem c5599tl_closed : every (GhostNGram.checkLocal c5599M c5599S 1) c5599tl.values = true := by
  decide +kernel
theorem c5599tr_closed : every (GhostNGram.checkLocal c5599M c5599S 1) c5599tr.values = true := by
  decide +kernel
theorem c5599t_closed : every (GhostNGram.checkLocal c5599M c5599S 1) c5599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c5599tl c5599tr (by decide +kernel) c5599tl_closed c5599tr_closed
noncomputable def c5599 : VerifiedNonhalting4 := ⟨c5599M,
  GhostNGram.check_neverHalts c5599M c5599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5599t_closed)⟩
noncomputable def c5600M : Machine 4 := unpackMachine4 21812999497
noncomputable def c5600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c43f13fc4ffc00c03f033f00f1
noncomputable def c5600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f0fc83fec0ff0ff
noncomputable def c5600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5600tl c5600tr
noncomputable def c5600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5600t⟩
theorem c5600tl_closed : every (GhostNGram.checkLocal c5600M c5600S 1) c5600tl.values = true := by
  decide +kernel
theorem c5600tr_closed : every (GhostNGram.checkLocal c5600M c5600S 1) c5600tr.values = true := by
  decide +kernel
theorem c5600t_closed : every (GhostNGram.checkLocal c5600M c5600S 1) c5600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5600tl c5600tr (by decide +kernel) c5600tl_closed c5600tr_closed
noncomputable def c5600 : VerifiedNonhalting4 := ⟨c5600M,
  GhostNGram.check_neverHalts c5600M c5600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5600t_closed)⟩
noncomputable def c5601M : Machine 4 := unpackMachine4 21816199497
noncomputable def c5601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f13fc40f100c0cfc3ff0cf1
noncomputable def c5601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f0fc83fec0ff0ff
noncomputable def c5601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5601tl c5601tr
noncomputable def c5601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5601t⟩
theorem c5601tl_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601tl.values = true := by
  decide +kernel
theorem c5601tr_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601tr.values = true := by
  decide +kernel
theorem c5601t_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5601tl c5601tr (by decide +kernel) c5601tl_closed c5601tr_closed
noncomputable def c5601 : VerifiedNonhalting4 := ⟨c5601M,
  GhostNGram.check_neverHalts c5601M c5601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5601t_closed)⟩
noncomputable def c5602M : Machine 4 := unpackMachine4 21819399497
noncomputable def c5602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcffcfffc3f0ffb03fc3fcfcd3fc4ccd03c403033f0ffc33c43f2
noncomputable def c5602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5602t⟩
theorem c5602t_closed : every (GhostNGram.checkLocal c5602M c5602S 1) c5602t.values = true := by
  decide +kernel
noncomputable def c5602 : VerifiedNonhalting4 := ⟨c5602M,
  GhostNGram.check_neverHalts c5602M c5602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5602t_closed)⟩
noncomputable def c5603M : Machine 4 := unpackMachine4 21889815497
noncomputable def c5603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3f0fc80cd3334cc3c034cfc03c433000c0c300cf330d
noncomputable def c5603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5603t⟩
theorem c5603t_closed : every (GhostNGram.checkLocal c5603M c5603S 1) c5603t.values = true := by
  decide +kernel
noncomputable def c5603 : VerifiedNonhalting4 := ⟨c5603M,
  GhostNGram.check_neverHalts c5603M c5603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5603t_closed)⟩
noncomputable def c5604M : Machine 4 := unpackMachine4 22145815497
noncomputable def c5604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f2330c0f100c033c33f0ccd
noncomputable def c5604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5604t⟩
theorem c5604t_closed : every (GhostNGram.checkLocal c5604M c5604S 1) c5604t.values = true := by
  decide +kernel
noncomputable def c5604 : VerifiedNonhalting4 := ⟨c5604M,
  GhostNGram.check_neverHalts c5604M c5604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5604t_closed)⟩
noncomputable def c5605M : Machine 4 := unpackMachine4 22209815497
noncomputable def c5605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3f2330fc3f03c430d00c033c33f0ccd
noncomputable def c5605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5605t⟩
theorem c5605t_closed : every (GhostNGram.checkLocal c5605M c5605S 1) c5605t.values = true := by
  decide +kernel
noncomputable def c5605 : VerifiedNonhalting4 := ⟨c5605M,
  GhostNGram.check_neverHalts c5605M c5605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5605t_closed)⟩
noncomputable def c5606M : Machine 4 := unpackMachine4 22337815497
noncomputable def c5606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccc3f0fc33f03c4ccd00c033c33f03f2
noncomputable def c5606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5606t⟩
theorem c5606t_closed : every (GhostNGram.checkLocal c5606M c5606S 1) c5606t.values = true := by
  decide +kernel
noncomputable def c5606 : VerifiedNonhalting4 := ⟨c5606M,
  GhostNGram.check_neverHalts c5606M c5606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5606t_closed)⟩
noncomputable def c5607M : Machine 4 := unpackMachine4 22465815497
noncomputable def c5607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf30fc8ccdf337c3333f0f3cfcf3c3c00c3c300cf00f1
noncomputable def c5607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5607t⟩
theorem c5607t_closed : every (GhostNGram.checkLocal c5607M c5607S 1) c5607t.values = true := by
  decide +kernel
noncomputable def c5607 : VerifiedNonhalting4 := ⟨c5607M,
  GhostNGram.check_neverHalts c5607M c5607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5607t_closed)⟩
noncomputable def c5608M : Machine 4 := unpackMachine4 22657815497
noncomputable def c5608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f233cc0f100c033c33f0ccd
noncomputable def c5608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5608t⟩
theorem c5608t_closed : every (GhostNGram.checkLocal c5608M c5608S 1) c5608t.values = true := by
  decide +kernel
noncomputable def c5608 : VerifiedNonhalting4 := ⟨c5608M,
  GhostNGram.check_neverHalts c5608M c5608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5608t_closed)⟩
noncomputable def c5609M : Machine 4 := unpackMachine4 22785815497
noncomputable def c5609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3ff00f13334cfc00c03300cf03fc
noncomputable def c5609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3f0fc8cf33fcff3f
noncomputable def c5609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5609tl c5609tr
noncomputable def c5609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5609t⟩
theorem c5609tl_closed : every (GhostNGram.checkLocal c5609M c5609S 1) c5609tl.values = true := by
  decide +kernel
theorem c5609tr_closed : every (GhostNGram.checkLocal c5609M c5609S 1) c5609tr.values = true := by
  decide +kernel
theorem c5609t_closed : every (GhostNGram.checkLocal c5609M c5609S 1) c5609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5609tl c5609tr (by decide +kernel) c5609tl_closed c5609tr_closed
noncomputable def c5609 : VerifiedNonhalting4 := ⟨c5609M,
  GhostNGram.check_neverHalts c5609M c5609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5609t_closed)⟩
noncomputable def c5610M : Machine 4 := unpackMachine4 22849815497
noncomputable def c5610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30fc8cf3f0fc3cd03c4ccd33f00300cc033c3ff0fcd
noncomputable def c5610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5610t⟩
theorem c5610t_closed : every (GhostNGram.checkLocal c5610M c5610S 1) c5610t.values = true := by
  decide +kernel
noncomputable def c5610 : VerifiedNonhalting4 := ⟨c5610M,
  GhostNGram.check_neverHalts c5610M c5610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5610t_closed)⟩
noncomputable def c5611M : Machine 4 := unpackMachine4 22977815497
noncomputable def c5611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff3fcc3f233cfc3f33340f10fc4cfc00c033c3ff0fcd
noncomputable def c5611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5611t⟩
theorem c5611t_closed : every (GhostNGram.checkLocal c5611M c5611S 1) c5611t.values = true := by
  decide +kernel
noncomputable def c5611 : VerifiedNonhalting4 := ⟨c5611M,
  GhostNGram.check_neverHalts c5611M c5611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5611t_closed)⟩
noncomputable def c5612M : Machine 4 := unpackMachine4 21889823497
noncomputable def c5612tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ada80176bcab6b7549af0eda80176bcab6b2549af2adaa5526bc3b6b2549af0edadd526bcab6a0025af0003dd526943b6a0025af0003a552694000000006000038003694000f2549a50edaa5526bc
noncomputable def c5612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b60005dea6ad800177a93b617549ea4ed849527a9ab612549ea6ad85d527a93b609549ea4ed800097a9ab600025ea4000012a91d00009548a0400049522810000a92a476ad825527a9
noncomputable def c5612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c5612tll c5612tlr
noncomputable def c5612trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x194e080002a4538201da0baa554076aa4a9556d5aa92a555b5682ea9553b6a005d4d4edadd52535ab6b75494d6adac952535000f25494d4edac952535000f75494d6ada8017535
noncomputable def c5612trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6d5a0baa12db568000bdf6d5aa92a12db56812a84b01daa92a12c07682ea84b6d5a0002e9db5682efac201da000123db56aa4fac26d5a04beb08076aa4fac201da0bbeb08076812a84b
noncomputable def c5612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810845378) c5612trl c5612trr
noncomputable def c5612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939562293) c5612tl c5612tr
noncomputable def c5612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xbdd5292a495481752a4a025400240018000), (unpackWindows 6 3 5 0x2ada9db56d5a03b40038000), c5612t⟩
theorem c5612tll_closed : every (GhostNGram.checkLocal c5612M c5612S 2) c5612tll.values = true := by
  decide +kernel
theorem c5612tlr_closed : every (GhostNGram.checkLocal c5612M c5612S 2) c5612tlr.values = true := by
  decide +kernel
theorem c5612tl_closed : every (GhostNGram.checkLocal c5612M c5612S 2) c5612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c5612tll c5612tlr (by decide +kernel) c5612tll_closed c5612tlr_closed
theorem c5612trl_closed : every (GhostNGram.checkLocal c5612M c5612S 2) c5612trl.values = true := by
  decide +kernel
theorem c5612trr_closed : every (GhostNGram.checkLocal c5612M c5612S 2) c5612trr.values = true := by
  decide +kernel
theorem c5612tr_closed : every (GhostNGram.checkLocal c5612M c5612S 2) c5612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810845378) c5612trl c5612trr (by decide +kernel) c5612trl_closed c5612trr_closed
theorem c5612t_closed : every (GhostNGram.checkLocal c5612M c5612S 2) c5612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939562293) c5612tl c5612tr (by decide +kernel) c5612tl_closed c5612tr_closed
noncomputable def c5612 : VerifiedNonhalting4 := ⟨c5612M,
  GhostNGram.check_neverHalts c5612M c5612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5612t_closed)⟩
noncomputable def c5613M : Machine 4 := unpackMachine4 22017823497
noncomputable def c5613tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b7c095b5c61f81c6d71b7e071b5c61f0256d70b7c03db5c0000000c0001c00cb1400740c2c50b7e071b5c
noncomputable def c5613tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b8a0717612d200f5d84b4a07176162281c5d8401c02502d00040c1404000940c1d000710307401e07102d
noncomputable def c5613tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c5613tlll c5613tllr
noncomputable def c5613tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x187c09606d61f81c81b5b7e07206d2df02581b5b7c05606d6e20255d84b7c05606d61f01581b4b7e07206d
noncomputable def c5613tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x7db72071f5261c81c7d89872071f5f6d581c7d1cb56071f5261581c7d89856071f472dc81c7d
noncomputable def c5613tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 118045106285) c5613tlrl c5613tlrr
noncomputable def c5613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 105361528673) c5613tll c5613tlr
noncomputable def c5613trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2261c5df8a1cb3d77d2872dc5df4a4987177e2800031470249896071f6262581c7d7db96071f4000c14702
noncomputable def c5613trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xb480258431cb25048cc72dc412337db00054fc72c00090f4989577e2a26255df8a7db9577e29260000f27
noncomputable def c5613trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134985670538) c5613trll c5613trlr
noncomputable def c5613trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x226258227389872089cdf6dc8227349896089cdf6d582273898000955d26158227389856089cd261c82273
noncomputable def c5613trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x7db000965db88095883898000965db8a071883622015620db8805588362281c620d888095883
noncomputable def c5613trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134995255923) c5613trrl c5613trrr
noncomputable def c5613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 48486619203) c5613trl c5613trr
noncomputable def c5613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30842297469) c5613tl c5613tr
noncomputable def c5613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x2596072056081c01571025000f40c009003000), (unpackWindows 12 2 6 0x6e26226df61f2df7db8984982d21cb007000), c5613t⟩
theorem c5613tlll_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613tlll.values = true := by
  decide +kernel
theorem c5613tllr_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613tllr.values = true := by
  decide +kernel
theorem c5613tll_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c5613tlll c5613tllr (by decide +kernel) c5613tlll_closed c5613tllr_closed
theorem c5613tlrl_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613tlrl.values = true := by
  decide +kernel
theorem c5613tlrr_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613tlrr.values = true := by
  decide +kernel
theorem c5613tlr_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 118045106285) c5613tlrl c5613tlrr (by decide +kernel) c5613tlrl_closed c5613tlrr_closed
theorem c5613tl_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 105361528673) c5613tll c5613tlr (by decide +kernel) c5613tll_closed c5613tlr_closed
theorem c5613trll_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613trll.values = true := by
  decide +kernel
theorem c5613trlr_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613trlr.values = true := by
  decide +kernel
theorem c5613trl_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134985670538) c5613trll c5613trlr (by decide +kernel) c5613trll_closed c5613trlr_closed
theorem c5613trrl_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613trrl.values = true := by
  decide +kernel
theorem c5613trrr_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613trrr.values = true := by
  decide +kernel
theorem c5613trr_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134995255923) c5613trrl c5613trrr (by decide +kernel) c5613trrl_closed c5613trrr_closed
theorem c5613tr_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 48486619203) c5613trl c5613trr (by decide +kernel) c5613trl_closed c5613trr_closed
theorem c5613t_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30842297469) c5613tl c5613tr (by decide +kernel) c5613tl_closed c5613tr_closed
noncomputable def c5613 : VerifiedNonhalting4 := ⟨c5613M,
  GhostNGram.check_neverHalts c5613M c5613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5613t_closed)⟩
noncomputable def c5614M : Machine 4 := unpackMachine4 22145823497
noncomputable def c5614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff30fc3ff00c0f20fcbf030c3403103c4f3c00c0c3c33f0ccd
noncomputable def c5614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5614t⟩
theorem c5614t_closed : every (GhostNGram.checkLocal c5614M c5614S 1) c5614t.values = true := by
  decide +kernel
noncomputable def c5614 : VerifiedNonhalting4 := ⟨c5614M,
  GhostNGram.check_neverHalts c5614M c5614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5614t_closed)⟩
noncomputable def c5615M : Machine 4 := unpackMachine4 22209823497
noncomputable def c5615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c400d3034cfc00c0c3c3cf0031
noncomputable def c5615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcc3f0ffc0333340f20fcbf03
noncomputable def c5615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c5615tl c5615tr
noncomputable def c5615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5615t⟩
theorem c5615tl_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tl.values = true := by
  decide +kernel
theorem c5615tr_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tr.values = true := by
  decide +kernel
theorem c5615t_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c5615tl c5615tr (by decide +kernel) c5615tl_closed c5615tr_closed
noncomputable def c5615 : VerifiedNonhalting4 := ⟨c5615M,
  GhostNGram.check_neverHalts c5615M c5615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5615t_closed)⟩
noncomputable def c5616M : Machine 4 := unpackMachine4 22337823497
noncomputable def c5616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cc40f10c34cfc00c0c3c3cf0031
noncomputable def c5616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfff0303c83f2f00fcc3
noncomputable def c5616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5616tl c5616tr
noncomputable def c5616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5616t⟩
theorem c5616tl_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616tl.values = true := by
  decide +kernel
theorem c5616tr_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616tr.values = true := by
  decide +kernel
theorem c5616t_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5616tl c5616tr (by decide +kernel) c5616tl_closed c5616tr_closed
noncomputable def c5616 : VerifiedNonhalting4 := ⟨c5616M,
  GhostNGram.check_neverHalts c5616M c5616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5616t_closed)⟩
noncomputable def c5617M : Machine 4 := unpackMachine4 22465823497
noncomputable def c5617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c5617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5617tll c5617tlr
noncomputable def c5617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c5617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c5617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5617trl c5617trr
noncomputable def c5617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5617tl c5617tr
noncomputable def c5617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5617t⟩
theorem c5617tll_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617tll.values = true := by
  decide +kernel
theorem c5617tlr_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617tlr.values = true := by
  decide +kernel
theorem c5617tl_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5617tll c5617tlr (by decide +kernel) c5617tll_closed c5617tlr_closed
theorem c5617trl_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617trl.values = true := by
  decide +kernel
theorem c5617trr_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617trr.values = true := by
  decide +kernel
theorem c5617tr_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5617trl c5617trr (by decide +kernel) c5617trl_closed c5617trr_closed
theorem c5617t_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5617tl c5617tr (by decide +kernel) c5617tl_closed c5617tr_closed
noncomputable def c5617 : VerifiedNonhalting4 := ⟨c5617M,
  GhostNGram.check_neverHalts c5617M c5617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5617t_closed)⟩
noncomputable def c5618M : Machine 4 := unpackMachine4 22593823497
noncomputable def c5618tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f59e1968e07d6600036b1f5980768e07d66b65a380003ad96794000000006036938000180000e000de50003e196794
noncomputable def c5618tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b2d863d00016c32c76b3d8076c25000e002d8f67b48003b1d0000000ca040002d9628100018658a04000016cb1d
noncomputable def c5618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154423347424) c5618tll c5618tlr
noncomputable def c5618trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6538201df68db155f598ed866d9ed20000e08efac6d1b4d3beb6c32d34efa8ed1b4d3beacb46d34077e196c55
noncomputable def c5618trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1df6c32b6c077800058f01de05b2b6cefac6d89b23bea002e6c8efa8ed89b23beacb626cab3d8000483
noncomputable def c5618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53236610) c5618trl c5618trr
noncomputable def c5618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013810749) c5618tl c5618tr
noncomputable def c5618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x11b6196c0ed8b46d86596cb00768da2cb44768db0c02d8002c0018000), (unpackWindows 7 3 5 0x159ecefabeb301df3da40038000), c5618t⟩
theorem c5618tll_closed : every (GhostNGram.checkLocal c5618M c5618S 2) c5618tll.values = true := by
  decide +kernel
theorem c5618tlr_closed : every (GhostNGram.checkLocal c5618M c5618S 2) c5618tlr.values = true := by
  decide +kernel
theorem c5618tl_closed : every (GhostNGram.checkLocal c5618M c5618S 2) c5618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154423347424) c5618tll c5618tlr (by decide +kernel) c5618tll_closed c5618tlr_closed
theorem c5618trl_closed : every (GhostNGram.checkLocal c5618M c5618S 2) c5618trl.values = true := by
  decide +kernel
theorem c5618trr_closed : every (GhostNGram.checkLocal c5618M c5618S 2) c5618trr.values = true := by
  decide +kernel
theorem c5618tr_closed : every (GhostNGram.checkLocal c5618M c5618S 2) c5618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53236610) c5618trl c5618trr (by decide +kernel) c5618trl_closed c5618trr_closed
theorem c5618t_closed : every (GhostNGram.checkLocal c5618M c5618S 2) c5618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013810749) c5618tl c5618tr (by decide +kernel) c5618tl_closed c5618tr_closed
noncomputable def c5618 : VerifiedNonhalting4 := ⟨c5618M,
  GhostNGram.check_neverHalts c5618M c5618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5618t_closed)⟩
noncomputable def c5619M : Machine 4 := unpackMachine4 22657823497
noncomputable def c5619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3400d3037c0d33f003100c0c3c3cf00f1
noncomputable def c5619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f03c83f2fc34ccdf337c33
noncomputable def c5619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c5619tl c5619tr
noncomputable def c5619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c5619t⟩
theorem c5619tl_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619tl.values = true := by
  decide +kernel
theorem c5619tr_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619tr.values = true := by
  decide +kernel
theorem c5619t_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c5619tl c5619tr (by decide +kernel) c5619tl_closed c5619tr_closed
noncomputable def c5619 : VerifiedNonhalting4 := ⟨c5619M,
  GhostNGram.check_neverHalts c5619M c5619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5619t_closed)⟩
noncomputable def c5620M : Machine 4 := unpackMachine4 22785823497
noncomputable def c5620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccd33f0ffc00c0c3c3cf0031
noncomputable def c5620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf30fcbc33fccfff3
noncomputable def c5620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5620tl c5620tr
noncomputable def c5620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5620t⟩
theorem c5620tl_closed : every (GhostNGram.checkLocal c5620M c5620S 1) c5620tl.values = true := by
  decide +kernel
theorem c5620tr_closed : every (GhostNGram.checkLocal c5620M c5620S 1) c5620tr.values = true := by
  decide +kernel
theorem c5620t_closed : every (GhostNGram.checkLocal c5620M c5620S 1) c5620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5620tl c5620tr (by decide +kernel) c5620tl_closed c5620tr_closed
noncomputable def c5620 : VerifiedNonhalting4 := ⟨c5620M,
  GhostNGram.check_neverHalts c5620M c5620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5620t_closed)⟩
noncomputable def c5621M : Machine 4 := unpackMachine4 22849823497
noncomputable def c5621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccd33f0ffc00c0c3c3cf0031
noncomputable def c5621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf30fcbc33fccfff3
noncomputable def c5621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5621tl c5621tr
noncomputable def c5621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5621t⟩
theorem c5621tl_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621tl.values = true := by
  decide +kernel
theorem c5621tr_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621tr.values = true := by
  decide +kernel
theorem c5621t_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5621tl c5621tr (by decide +kernel) c5621tl_closed c5621tr_closed
noncomputable def c5621 : VerifiedNonhalting4 := ⟨c5621M,
  GhostNGram.check_neverHalts c5621M c5621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5621t_closed)⟩
noncomputable def c5622M : Machine 4 := unpackMachine4 22977823497
noncomputable def c5622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd03c430d3334ffc00c4f3c00c0c3c33f0331
noncomputable def c5622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff30fcbc33fccfc3f
noncomputable def c5622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5622tl c5622tr
noncomputable def c5622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5622t⟩
theorem c5622tl_closed : every (GhostNGram.checkLocal c5622M c5622S 1) c5622tl.values = true := by
  decide +kernel
theorem c5622tr_closed : every (GhostNGram.checkLocal c5622M c5622S 1) c5622tr.values = true := by
  decide +kernel
theorem c5622t_closed : every (GhostNGram.checkLocal c5622M c5622S 1) c5622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5622tl c5622tr (by decide +kernel) c5622tl_closed c5622tr_closed
noncomputable def c5622 : VerifiedNonhalting4 := ⟨c5622M,
  GhostNGram.check_neverHalts c5622M c5622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5622t_closed)⟩
noncomputable def c5623M : Machine 4 := unpackMachine4 21765031497
noncomputable def c5623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0c38fcd0fcbc3f0fc4ffc03c43f000c00f033f0ccd
noncomputable def c5623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5623t⟩
theorem c5623t_closed : every (GhostNGram.checkLocal c5623M c5623S 1) c5623t.values = true := by
  decide +kernel
noncomputable def c5623 : VerifiedNonhalting4 := ⟨c5623M,
  GhostNGram.check_neverHalts c5623M c5623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5623t_closed)⟩
noncomputable def c5624M : Machine 4 := unpackMachine4 21768231497
noncomputable def c5624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc830e03c403033f0ccd
noncomputable def c5624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5624t⟩
theorem c5624t_closed : every (GhostNGram.checkLocal c5624M c5624S 1) c5624t.values = true := by
  decide +kernel
noncomputable def c5624 : VerifiedNonhalting4 := ⟨c5624M,
  GhostNGram.check_neverHalts c5624M c5624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5624t_closed)⟩
noncomputable def c5625M : Machine 4 := unpackMachine4 21781031497
noncomputable def c5625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc30ef0fcccd00c0cfc03c43f2
noncomputable def c5625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5625t⟩
theorem c5625t_closed : every (GhostNGram.checkLocal c5625M c5625S 1) c5625t.values = true := by
  decide +kernel
noncomputable def c5625 : VerifiedNonhalting4 := ⟨c5625M,
  GhostNGram.check_neverHalts c5625M c5625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5625t_closed)⟩
noncomputable def c5626M : Machine 4 := unpackMachine4 21787431497
noncomputable def c5626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c5626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fc3f23f340320cc830e
noncomputable def c5626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5626tl c5626tr
noncomputable def c5626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5626t⟩
theorem c5626tl_closed : every (GhostNGram.checkLocal c5626M c5626S 1) c5626tl.values = true := by
  decide +kernel
theorem c5626tr_closed : every (GhostNGram.checkLocal c5626M c5626S 1) c5626tr.values = true := by
  decide +kernel
theorem c5626t_closed : every (GhostNGram.checkLocal c5626M c5626S 1) c5626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5626tl c5626tr (by decide +kernel) c5626tl_closed c5626tr_closed
noncomputable def c5626 : VerifiedNonhalting4 := ⟨c5626M,
  GhostNGram.check_neverHalts c5626M c5626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5626t_closed)⟩
noncomputable def c5627M : Machine 4 := unpackMachine4 21797031497
noncomputable def c5627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8fcd0cc833e3334ffc03c4ff000c0cf033f03cd
noncomputable def c5627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5627t⟩
theorem c5627t_closed : every (GhostNGram.checkLocal c5627M c5627S 1) c5627t.values = true := by
  decide +kernel
noncomputable def c5627 : VerifiedNonhalting4 := ⟨c5627M,
  GhostNGram.check_neverHalts c5627M c5627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5627t_closed)⟩
noncomputable def c5628M : Machine 4 := unpackMachine4 21800231497
noncomputable def c5628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc833e0ff8cf100c0cfc03c4ccd
noncomputable def c5628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5628t⟩
theorem c5628t_closed : every (GhostNGram.checkLocal c5628M c5628S 1) c5628t.values = true := by
  decide +kernel
noncomputable def c5628 : VerifiedNonhalting4 := ⟨c5628M,
  GhostNGram.check_neverHalts c5628M c5628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5628t_closed)⟩
noncomputable def c5629M : Machine 4 := unpackMachine4 21813031497
noncomputable def c5629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fc3f20cfbf3f33340f10fc4cfc00c00f03ff0fcd
noncomputable def c5629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5629t⟩
theorem c5629t_closed : every (GhostNGram.checkLocal c5629M c5629S 1) c5629t.values = true := by
  decide +kernel
noncomputable def c5629 : VerifiedNonhalting4 := ⟨c5629M,
  GhostNGram.check_neverHalts c5629M c5629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5629t_closed)⟩
noncomputable def c5630M : Machine 4 := unpackMachine4 21816231497
noncomputable def c5630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33ef0fcccd00c0cfc03c43f2
noncomputable def c5630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5630t⟩
theorem c5630t_closed : every (GhostNGram.checkLocal c5630M c5630S 1) c5630t.values = true := by
  decide +kernel
noncomputable def c5630 : VerifiedNonhalting4 := ⟨c5630M,
  GhostNGram.check_neverHalts c5630M c5630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5630t_closed)⟩
noncomputable def c5631M : Machine 4 := unpackMachine4 21761839497
noncomputable def c5631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cfcccd00c0cfc03c43f2
noncomputable def c5631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5631t⟩
theorem c5631t_closed : every (GhostNGram.checkLocal c5631M c5631S 1) c5631t.values = true := by
  decide +kernel
noncomputable def c5631 : VerifiedNonhalting4 := ⟨c5631M,
  GhostNGram.check_neverHalts c5631M c5631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5631t_closed)⟩
noncomputable def c5632M : Machine 4 := unpackMachine4 21953855497
noncomputable def c5632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00f1c3c7c3c00c0c3030f0cfc
noncomputable def c5632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f00c3f233f7cfdc0cb3f2
noncomputable def c5632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5632tl c5632tr
noncomputable def c5632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5632t⟩
theorem c5632tl_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632tl.values = true := by
  decide +kernel
theorem c5632tr_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632tr.values = true := by
  decide +kernel
theorem c5632t_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5632tl c5632tr (by decide +kernel) c5632tl_closed c5632tr_closed
noncomputable def c5632 : VerifiedNonhalting4 := ⟨c5632M,
  GhostNGram.check_neverHalts c5632M c5632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5632t_closed)⟩
noncomputable def c5633M : Machine 4 := unpackMachine4 22017855497
noncomputable def c5633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff003f00fff2cfc8ff2000fcfdc3c4cfdf3f0030f0f0cfc03c43f2
noncomputable def c5633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5633t⟩
theorem c5633t_closed : every (GhostNGram.checkLocal c5633M c5633S 1) c5633t.values = true := by
  decide +kernel
noncomputable def c5633 : VerifiedNonhalting4 := ⟨c5633M,
  GhostNGram.check_neverHalts c5633M c5633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5633t_closed)⟩
noncomputable def c5634M : Machine 4 := unpackMachine4 22337855497
noncomputable def c5634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f43f2f00c0f103f7c3c00c0c3c33f0cfd
noncomputable def c5634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5634t⟩
theorem c5634t_closed : every (GhostNGram.checkLocal c5634M c5634S 1) c5634t.values = true := by
  decide +kernel
noncomputable def c5634 : VerifiedNonhalting4 := ⟨c5634M,
  GhostNGram.check_neverHalts c5634M c5634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5634t_closed)⟩
noncomputable def c5635M : Machine 4 := unpackMachine4 22593855497
noncomputable def c5635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c5635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5635t⟩
theorem c5635t_closed : every (GhostNGram.checkLocal c5635M c5635S 1) c5635t.values = true := by
  decide +kernel
noncomputable def c5635 : VerifiedNonhalting4 := ⟨c5635M,
  GhostNGram.check_neverHalts c5635M c5635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5635t_closed)⟩
noncomputable def c5636M : Machine 4 := unpackMachine4 22977855497
noncomputable def c5636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8ffdfff7c33f3f40f133f4cfc00c3c3cf3f03fd
noncomputable def c5636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5636t⟩
theorem c5636t_closed : every (GhostNGram.checkLocal c5636M c5636S 1) c5636t.values = true := by
  decide +kernel
noncomputable def c5636 : VerifiedNonhalting4 := ⟨c5636M,
  GhostNGram.check_neverHalts c5636M c5636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5636t_closed)⟩
noncomputable def c5637M : Machine 4 := unpackMachine4 21768263497
noncomputable def c5637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70f100f703d30c7c3100c0cfcf3f00f1
noncomputable def c5637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff0ce333bcce3fcbff2f3f43f2cfc80ce
noncomputable def c5637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5637tl c5637tr
noncomputable def c5637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5637t⟩
theorem c5637tl_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637tl.values = true := by
  decide +kernel
theorem c5637tr_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637tr.values = true := by
  decide +kernel
theorem c5637t_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5637tl c5637tr (by decide +kernel) c5637tl_closed c5637tr_closed
noncomputable def c5637 : VerifiedNonhalting4 := ⟨c5637M,
  GhostNGram.check_neverHalts c5637M c5637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5637t_closed)⟩
noncomputable def c5638M : Machine 4 := unpackMachine4 21771463497
noncomputable def c5638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f130f7c3df3f3c3100c0c3033f00f1
noncomputable def c5638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff00e333bccecfc8ff2f3f40320fcbff2
noncomputable def c5638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5638tl c5638tr
noncomputable def c5638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5638t⟩
theorem c5638tl_closed : every (GhostNGram.checkLocal c5638M c5638S 1) c5638tl.values = true := by
  decide +kernel
theorem c5638tr_closed : every (GhostNGram.checkLocal c5638M c5638S 1) c5638tr.values = true := by
  decide +kernel
theorem c5638t_closed : every (GhostNGram.checkLocal c5638M c5638S 1) c5638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5638tl c5638tr (by decide +kernel) c5638tl_closed c5638tr_closed
noncomputable def c5638 : VerifiedNonhalting4 := ⟨c5638M,
  GhostNGram.check_neverHalts c5638M c5638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5638t_closed)⟩
noncomputable def c5639M : Machine 4 := unpackMachine4 21774663497
noncomputable def c5639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4ffdf0f4ff1ffc4cfdf3c40f133c4ffc00c0cfcf0c43f1
noncomputable def c5639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfffffff3fc0ffc3fc3ffc0fcfceff3bcce0fc8cce0f3bc3f
noncomputable def c5639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5639tl c5639tr
noncomputable def c5639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5639t⟩
theorem c5639tl_closed : every (GhostNGram.checkLocal c5639M c5639S 1) c5639tl.values = true := by
  decide +kernel
theorem c5639tr_closed : every (GhostNGram.checkLocal c5639M c5639S 1) c5639tr.values = true := by
  decide +kernel
theorem c5639t_closed : every (GhostNGram.checkLocal c5639M c5639S 1) c5639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5639tl c5639tr (by decide +kernel) c5639tl_closed c5639tr_closed
noncomputable def c5639 : VerifiedNonhalting4 := ⟨c5639M,
  GhostNGram.check_neverHalts c5639M c5639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5639t_closed)⟩
noncomputable def c5640M : Machine 4 := unpackMachine4 21787463497
noncomputable def c5640tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4cfc00c0c303cc0ffc
noncomputable def c5640tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dffc4c3df0f7f3d
noncomputable def c5640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c5640tll c5640tlr
noncomputable def c5640trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800efff40320fc8c0e
noncomputable def c5640trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffce333bcce3f3bc3f
noncomputable def c5640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c5640trl c5640trr
noncomputable def c5640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5640tl c5640tr
noncomputable def c5640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5640t⟩
theorem c5640tll_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640tll.values = true := by
  decide +kernel
theorem c5640tlr_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640tlr.values = true := by
  decide +kernel
theorem c5640tl_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c5640tll c5640tlr (by decide +kernel) c5640tll_closed c5640tlr_closed
theorem c5640trl_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640trl.values = true := by
  decide +kernel
theorem c5640trr_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640trr.values = true := by
  decide +kernel
theorem c5640tr_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c5640trl c5640trr (by decide +kernel) c5640trl_closed c5640trr_closed
theorem c5640t_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5640tl c5640tr (by decide +kernel) c5640tl_closed c5640tr_closed
noncomputable def c5640 : VerifiedNonhalting4 := ⟨c5640M,
  GhostNGram.check_neverHalts c5640M c5640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5640t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
