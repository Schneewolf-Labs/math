import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c723M : Machine 4 := unpackMachine4 18707847447
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f13cfc430f13f0c4ff310f3c400313c0c4033c000000f0003cf00c31
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0c0cc3c330fccc03ce03f3830ce3ffc400c20f3383fce
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 18707847467
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcccec308cc230cf031f0c733c000033c00c40c2
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 18711055207
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c3cc003f0c33800c20330830333c034f03100cc400c000003c000000c4030d
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 18711095207
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc4030d3c3c4fcf13cfc4fc313ccc40031000000c003c0c4ff31
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c330cccc3f330cf383fce0030830ce0f3383033
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18711135207
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308cce30cfc310000cc000c433d
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 18717455207
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00cfc30ce0c0cc30f33c0c4f00d00003c000000c400c2
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 18717535207
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcf330cccf300fcccef0f40c2f0c4000f00003130f7cce
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 18723847327
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c233f8c33f030031000000c3033c31
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 18739847227
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c233f8c330f30031000000c0333c31
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 18739847287
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b031f0c40c23f33fcc00003cccf30031
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ff30cfc33f308cfef3f803f
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 18739847327
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc40c313f0c4ff3103f300031000000f0000f30f031
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0f0cc3f33000fc3ffe0030830fe0f3f83033
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 18739847467
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfe30cfc3100003fc00c40c2
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 18739847487
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cfcfe30cc03f0308031f0c4ffc00003fcfff0cfe
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 18739847567
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b6602d6ef26d9e6f9bb4000c02d6ef20d980b5bbc9b675be6ed000866f9bb40000000040000856f9bb483675be6ed20d9e6f9bb4
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x41b7cdf3380005f37842041a5adf339b3696b7cce00005ade069b378005aa633d60000a04000000228100000114c080678005aae
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2676972585601) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b6602d5b7db3680059d7002002d5b7e0d980b56df9b660001e5c00300027976cde000120c067800058b83660001e5c10680059d7
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b36df379e7041a5ade79db3696b79e7041b7cde79e0d9e6f96df83675be5b7e6d9d6f96df00219be5b7e6d9e6f96df
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238682847) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870155447502) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf35be6f9b96b7016a00140010000), (unpackWindows 9 3 5 0x4db383660041b3780cf6cda08340030000), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2676972585601) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238682847) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870155447502) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 18743095207
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf34ff313cfc4fff13c0c40c31000000f00000c4fc31
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0f0cc3f33000fc3ffe0030830fe0f3f83033
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 18746247207
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffe03083c20000031f0c4cfe
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 18749447207
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc03ff0ffcff30cccfef3fbc310000031030bc33
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 18944679247
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c3cc003f000cc00c203308303300034003100cc400cc0000000c000f3000cd
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 18944711247
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34002003430d03343cc00c43c000000c00330331
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfccf30fccff30cccf33030803330cc0f3
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 18944719247
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433100343cc00000c00330031
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf300fc333030803330ccf33
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 18944751247
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf703100f70cc0000cc00330031
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccc230080c2c30b033
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 18944775247
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f40cc00000c00f003cc
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf330ff40c230cccf3
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 18944799247
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0cc403d0cf43cc00003c00330031
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fccff300fc0f30308c333ccccf3
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 18954247267
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3031ff30031cf33ccc0f30fccc3333c003330c000000c00f00ccc
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce0c3b30e003bcc20f0b00ec308302030bf31ccc4f310008cc2
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f3cc3f303ccf33fccccf3f0cc03330cc3ce333bccecf38333
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc33fccfcc3f00ff03ff0fff3f
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 18957447267
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30031cf33ccc0f30fccc3333c003330c000000c00f00ccc
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33b0ce0c3800ec03b30e33080c2c308f310cc7331fcc7cc2
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff333cff3303cfcf30cccc33f0cf3cef3383ce00ccf33
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc33fccfcc3f00ff03ff0fff3f
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 18970247267
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3830e000830203083cc00c43c000000c00330331
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfccf30fccff30cccf330f3803330cc0f3
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 18973447267
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3833103083cc00000c00330031
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf300fc333033803330ccf33
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 18995847267
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e00c433103080cc00000c00f003cc
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303f83fe30cccf3
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 19005447267
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc40c200f83cc00003c00330031
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fccff300fc0f30ff8c333ccccf3
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 18944647327
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc03103080cc00003000f30c33
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 18944647347
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc33103083cc00000cc00c4c33
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 18944647367
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcff300fccf33ccc0f30fcc0c20cc43020f300000f000cc00c4c33
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 18944647387
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33cc3333cccff303080310cc40cc00000c00f30c33
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 18944679427
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0f00fc0ff00cc00003c00fc03cc0
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc3cf3f3c03f3cfc
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333030b03330ccf0d3037c0d0c37f0d
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fc3f303cf0f333cf3f3
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 18944695427
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f0034c0d0308c3c03f3c000000c0000f0031
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 18944703427
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d0308c3303f00310003c0030f000d
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 18944719427
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340c230cc0fc0003c0030f0031
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 18944751427
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d00c703130f4c3c03f0cc00003c00f3030fc
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffcc2c0ccc33030b0c23cf7f3df008cc2
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 18944775427
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f40c230cc0fc0003c0030f0031
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 18944783427
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf0f43f130f40fdf3f00fc33f0c3c0003c00f0f0031
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc3300fc3c2fff40c230cfc3f
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 18944799427
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc00c7c3c0003c0030f00fc
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fc03f0308c33f0ccc3f
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 18944751447
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf703130f433d03f30fc0000cc0f300031
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cc03fc308cc2fcf7c02030bcc2
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 18944783447
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f40fdf3f40310fc4cfc00000fcf3f0c3d
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc3303083c2f0cfc3f
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 18954247467
noncomputable def c766tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03c000000c0c3033c0
noncomputable def c766tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc70310cc7ffc0ff33fc3ff0031
noncomputable def c766tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c766tlll c766tllr
noncomputable def c766tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c308302fcc4002c00b302
noncomputable def c766tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3bc0e0c3b00e0f0b3c20038c0e
noncomputable def c766tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c766tlrl c766tlrr
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c766tll c766tlr
noncomputable def c766trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf38ccefc380cec33bcce
noncomputable def c766trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff3303cc33300ccc33f0ccf33
noncomputable def c766trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c766trll c766trlr
noncomputable def c766trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0fc03f0fccff3ffcf03f
noncomputable def c766trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c766trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c766trrl c766trrr
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c766t⟩
theorem c766tlll_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlll.values = true := by
  decide +kernel
theorem c766tllr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tllr.values = true := by
  decide +kernel
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c766tlll c766tllr (by decide +kernel) c766tlll_closed c766tllr_closed
theorem c766tlrl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlrl.values = true := by
  decide +kernel
theorem c766tlrr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlrr.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c766tlrl c766tlrr (by decide +kernel) c766tlrl_closed c766tlrr_closed
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trll_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trll.values = true := by
  decide +kernel
theorem c766trlr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trlr.values = true := by
  decide +kernel
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c766trll c766trlr (by decide +kernel) c766trll_closed c766trlr_closed
theorem c766trrl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trrl.values = true := by
  decide +kernel
theorem c766trrr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trrr.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c766trrl c766trrr (by decide +kernel) c766trrl_closed c766trrr_closed
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 18970247467
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038002030800e0ff003100000c003f0331
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ccccf300fcc333c38cce00cc333
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 18944647527
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccf330ccf333fcc0310cc40fc00003c00ff00c2
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 18944663547
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c2ccf3400c230334c3f1c003433cd00fc40031c00c700fc0000000fc3c3f303f1
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ff00fff03ff0c3ff003f3c0ff30fffc0cf3fc20c0cccfc203f0b0fc20ff08003f
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 18944679547
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc40031c00c403f10c3f330fc0000000fcc03f0f0fc
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc20030b00c23030833cd00f3703cd30f3733cd
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ffc0cc003fc00fc303333f083fc2cff08f033
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ffcc3fc03ffc0ffcc0ff3c0fc00ffc03fc30ff
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208959) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208959) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 18944695547
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c00003000cf00fc
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3083cd3f37fcd0334ccd00c40f10fc7ccd
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03ffccccf330cfc333ccfcf3
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 18944703547
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc00c4331f3f03fc00000fc33f0ffc
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20f34fcdff34f0d3037c0d0c37f0d
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03ffccccf330cfc333ccfcf3
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 18944719547
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00000c003f3cfc
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230cffcd0fc43cd3f340c2
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 18944735547
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff40c20fc43fd3ff4ffcfff0cfc00000fcf3f0031
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc3300fc0ff
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 18944759547
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083fd3ff7ffdf3f003100000fc33f03f1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 18944775547
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c003f3cfc
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230cfffd0fc43fd3ff40c2
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 18944783547
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083fd3ff7ffdf3f003100000fc33f03f1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 18944799547
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c003f3cfc
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230cfffd0fc43fd3ff40c2
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30fc3f3fccccf3f3ccff3
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 18954247567
noncomputable def c779tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03c000000c0c3033c0
noncomputable def c779tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc70310cc7ffc0ff33fc3ff0031
noncomputable def c779tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c779tlll c779tllr
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33830ecc3800e3f0bfc2c0383c2330bcc2030bf310008302c30b3c2
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c779tll c779tlr
noncomputable def c779trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffce00cf3ce333bcce0f38fce
noncomputable def c779trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfcf30fcc0f30cccf33fccccf3
noncomputable def c779trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c779trll c779trlr
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0ffff3fccfcf3ff0fc03fc0fcc3f0cfc0ff
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779tlll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tlll.values = true := by
  decide +kernel
theorem c779tllr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tllr.values = true := by
  decide +kernel
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c779tlll c779tllr (by decide +kernel) c779tlll_closed c779tllr_closed
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trll.values = true := by
  decide +kernel
theorem c779trlr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trlr.values = true := by
  decide +kernel
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c779trll c779trlr (by decide +kernel) c779trll_closed c779trlr_closed
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 18963847567
noncomputable def c780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c00003000cf00fc
noncomputable def c780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcef3383ce3f380ce00c40c20f08cce
noncomputable def c780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c780tll c780tlr
noncomputable def c780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300fccf3f0ccf33fccfcf3
noncomputable def c780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c780trl c780trr
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tll_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tll.values = true := by
  decide +kernel
theorem c780tlr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tlr.values = true := by
  decide +kernel
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c780tll c780tlr (by decide +kernel) c780tll_closed c780tlr_closed
theorem c780trl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780trl.values = true := by
  decide +kernel
theorem c780trr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780trr.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c780trl c780trr (by decide +kernel) c780trl_closed c780trr_closed
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 18970247567
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40023ff3ffc00c4cfcf3f03c000000c003f03fc
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff38f0efc383ce303bc0e03083c2003830e
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33ccff3330cfc330ccc0f3
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 18973447567
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00000c003f3cfc
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc33f0ccfce03083c20f3bfce
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c782tll c782tlr
noncomputable def c782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trl.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trr.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 18995847567
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00003c003f3cfc
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cc3fe0cc40c20f08ffe
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c783tll c783tlr
noncomputable def c783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783trl.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783trr.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 19005447567
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c003f3cfc
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0ccffe03083c20ffbffe
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff333cfcf30fcfff3
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 18944647587
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0fccf3333ccff303080310cc40fc00003c00ff0c33
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 19008655267
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x80c203370cd333703103c700c000000c00c70f1
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00ff03f30fc03330cf3c233083c23f0bc33
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 19008655287
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c203370cd333703103c700c000000c00c70f1
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03fc0fcc3f00ccc330f0b3c23f0bc33
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 19008655387
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f30cc3c200cfc3333340f1033700c000000c00c40c2
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 19008655527
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf330f340c230cccf3
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 19008655587
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fccff00fc000003cc0f30fc
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bfcd03083cd0334ccdf334fcd
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c790tll c790tlr
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f3fcfff3f3cfc3303cccf30fccc3f
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 19043871207
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c233340cdc33400200340f1c3c40310000c00c0c700d
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03ff0cc03f30ff03e00ccfc20f0b3c200f8c33
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 19059871207
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03343cd030803100000c00f00331
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303f83fe30cccf3
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 19008695207
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc3cd030803100003000334c33
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 19008703207
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc3cd030833100000310334c33
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 19043911207
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x34c0d03c7fc000c43f1f303f003303c000000c003c00fc0
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0803e0c0bfcd00080c20f34ccdf337f0d0c34f0d0334fcd
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f303ccf33fccccf3f0cc03330ccf3ef0f833efcf8333
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc33f3cfcc3fffcc03ff0fff3f
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 19008719207
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3333cccc3303083c2f0ccfcdf3343cd033400000c40f13337fcd
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0ffff3f3ccff300fcf3f
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 19008735267
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2f3f70fd33f7002c3c703103c7c0c0000c0c00c40fd
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03ff0cc03f30fffc200cf3c2f3083c23f08c33
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 19008735527
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33ccff300fcc3303f43fd0308f33
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 19008775207
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccf330ccf333fcc0fd0ff403100003c00cc40c2
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 19008783207
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083fd3ff7ffd03f4cfd00000310fc7cfd
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 19027991207
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f38303300f083ffd0030803ce033f400fd0c3f40031000000f00030c43cfd
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc3c3f0c0fc0c3f0fcfcf3f33ffcc3f330f0ccfc333fccc003f
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 19008799207
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0c20f08c3303f4cfd00000310fc7cfd
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 19075847527
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303383ce30cccf3
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 19079175207
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f433d03f403100000c00f00331
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303383ce30cccf3
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 19091847207
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc0ce0f3803100003000308c33
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 19095047207
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc0ce0f3833100000310308c33
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 19107847527
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33ccff300fcc3303080fe0ff8f33
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 19123847207
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccf330ccf333fcc0c203f803100003c00cc43fe
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 24384751427
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0c403dc0f703c0000c0000f0031
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc300fc0c3c308cc2c00f0c3
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 24384775427
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0cf433100f40c20cf0cc000f0f000000c000300031
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 24384783427
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f100c40f13ff3cfc0ff3ffc03f0c3cf0f3c000000c0000f0cfc
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff030c0c20f083c33ff7cfd0ff40fd30f7c3d33f7ffd
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 24403847447
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0338ff103083ce3cc403130c403c00003000cf0cf1
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 24407047447
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0338ff103083ce3cc4c310cc433c000003c00c4cf1
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 24410247447
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000003c00c4302
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 24413447447
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc403c00000c00f0033c
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc3ce3fc40c20338303
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 24435847447
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0fe3fc40c20ff8f3130c43310cf00000f0003c00c4cf1
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 24384647467
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330c03f030ccc2c00f0c3030b031300b03c000003c00c70c2
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 24403847487
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c4ccc0000f00c3c00c00c30000000c00033000c0c0
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c030cc0c00c3003380cce0f0c43331003083003
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 24407047487
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310cf003cc0f33000003000c30333c
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fc30ccc3c0fcc033c0c0cec308cc2c3380c3
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 24435847487
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30800310c0c40f31000f00f3c00000c00000f00c0fc
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff000ff303f03cfc0cc3003f830030030c33c3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 24439047487
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c310fc40c203f03fc000300000f0031
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc03f300c0c30f0cc3f
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 24467943207
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f033833d03083ce3fc4f3133c4031000030030c403d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 24499943207
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0fe0cf40c20ff8ff13cc4cf130c40000f000310cc403d
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 24547975207
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00f833d030833e0cc4cc000c4f000000c00030003d
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 25043847227
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f0308c313cc40ce3c330c030303000003000cc00031
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 25047047227
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f03083313cc40ce00c4c0c3c333000003000c300c31
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 25050247227
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380f300c4c3100030003030302
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 25075847227
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fc0c230c43313cc40fe
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 25079047227
noncomputable def c829tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x278a217772ca3a975ddcb28ea000872c9e280021cb28ea217772cc51c0001081d3c00004200000000040013c0000408751c000108313c0000420
noncomputable def c829tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d47010ba5cc51c042e970009dd77c44a3a775df112789dd77c44002685df1128e9a177c440026000b1128e98008c449e260023112789a177c44
noncomputable def c829tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717201692460) c829tlll c829tllr
noncomputable def c829tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d77281a3a800216e713c2eeba5c00000008a040002177281c51cbbae97013c2eeba5c74f0042e97313c010ba5c751cbbae971d3c2eeba5c
noncomputable def c829tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2789a1775e1002775dd78678980085e1002685dd7868e9a1775e19e2975dd6e400980085e1a3a885dd6e678a21775b9a3a975dd6e68e980085e1
noncomputable def c829tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717103719865) c829tlrl c829tlrr
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84826700380) c829tll c829tlr
noncomputable def c829trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eebbce751cbbaef3813c010bbce74f0042ef3b13c010bbce0000042ef39d47010bbce9e2775dd78400000453020000bb94c0b147010bbce
noncomputable def c829trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31472eeb65204f0bbad949d3c010b652c4f0042d949d472eeb652751c042d94b147010b65204f0bbaef39d3c2eebbcec4f0bbaef3813c010b652
noncomputable def c829trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386362477518) c829trll c829trlr
noncomputable def c829trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x278621778afa39975de2be8e600088af9e1800222be8e621778af000d75de25c000005199bc4f0bbad9480030002897000c85de25c0002ef199b
noncomputable def c829trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4f0bbc66cf1472ef19b304f0bbc66cdd3c2ef19b374f004466cf13c01119b3751c04466cf14701119b304f004466cdd472ef19b3
noncomputable def c829trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2716127951023) c829trrl c829trrr
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2009020151378) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811556754913) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x175dd0bbaeeb021600200010000), (unpackWindows 11 3 5 0x189e1d3c02789e294752789d1d300278a39d470000), c829t⟩
theorem c829tlll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlll.values = true := by
  decide +kernel
theorem c829tllr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tllr.values = true := by
  decide +kernel
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717201692460) c829tlll c829tllr (by decide +kernel) c829tlll_closed c829tllr_closed
theorem c829tlrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrl.values = true := by
  decide +kernel
theorem c829tlrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrr.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717103719865) c829tlrl c829tlrr (by decide +kernel) c829tlrl_closed c829tlrr_closed
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84826700380) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trll.values = true := by
  decide +kernel
theorem c829trlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trlr.values = true := by
  decide +kernel
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386362477518) c829trll c829trlr (by decide +kernel) c829trll_closed c829trlr_closed
theorem c829trrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrl.values = true := by
  decide +kernel
theorem c829trrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrr.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2716127951023) c829trrl c829trrr (by decide +kernel) c829trrl_closed c829trrr_closed
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2009020151378) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811556754913) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 25024655267
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30800dc037002f0300310000c003033031
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc200cf0f3
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 25024703267
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c7f00c000c7300c0000030000c030f00c
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030800c2c0308c002f00c4000dc0037c002
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cff0c20c30b30c23c30b0033
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300fff0f30c3cf30f33c3cc003f
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 25024711267
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c034002c008031c0c4c0c0000c00f03000d
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 25024719267
noncomputable def c833tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4fb2252a9a3d67a94a550cfb2000a9a13ec804aa68f59e0009543d67804a55000000000403cc480001000032000bd33d67894a550
noncomputable def c833tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x322a535153eb004ad3d4fac252b4f53eb294ad3d00134a6bdd00000002281066201529a00988954a680262a5529a33e60002d25
noncomputable def c833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1369198340712) c833tll c833tlr
noncomputable def c833trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc000a65c09f2a94b6acf98000120c000535d48300000114c0819f000060a067c015359409f0954d65027ca55359409f0a94b6a
noncomputable def c833trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12aa6a3ec09f295acdb00014a6bb9c00c8a9a8fb4fac2551f4d3eb29547d300014a6ba9c19f005acb34fac0151f4c09f095acdb
noncomputable def c833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 343195) c833trl c833trr
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1252609349) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14a6954a0a9452a8255002a294a129401280010000), (unpackWindows 7 3 5 0xcf809f00194fad9f300048000), c833t⟩
theorem c833tll_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tll.values = true := by
  decide +kernel
theorem c833tlr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tlr.values = true := by
  decide +kernel
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1369198340712) c833tll c833tlr (by decide +kernel) c833tll_closed c833tlr_closed
theorem c833trl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trl.values = true := by
  decide +kernel
theorem c833trr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trr.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 343195) c833trl c833trr (by decide +kernel) c833trl_closed c833trr_closed
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 2) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1252609349) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 25024791267
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f7002f0300310000c003033031
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc200cf0f3
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 25024799267
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f7002f0300310000c003033031
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc200cf0f3
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 25024655287
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c400dc037c0c0000c003030031
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 25024695287
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fcc00d00308c0330c0300031000003000cc000000d
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 25024711287
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c034002c008031c0c4c0c0000c00f03000d
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 25024775287
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc3000310c033300c0cc300cc00f30030c0000033000cc3033cc0
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033f303cc0cf3333cc0cc2300ccc33d300f4033d0030800f3
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 25024791287
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c403dc0f7c0c0000c003030031
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 25024695427
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fc00d30340c200f0c3c0000c00f000031
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 25024703427
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340c203cc0310003c0030f000d
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 25024775427
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f40c203cc0fc0003c0030f0031
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 25024783427
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03cc3f300ffffd03083fd33f7cfd3ff43c2
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 25043847447
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c7c31fcc433c000030030f0f3c
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f380f300fccce3fc7ff103083ce
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 25053447447
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3f380c233380f3f3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 25024655467
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30800dc037c02f0f00310000c0030f3031
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 25024695467
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d0c0f0003100034f000000003000cc000003c
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc033003cc00c20c03430023c008c033
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0xf0fc300), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 25024711467
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c034002c008031c0c4c3c0000c00f0f000d
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 25024791467
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f7c02f0f00310000c0030f3031
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 25024799467
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f7c02f0f00310000c0030f3031
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 25024695487
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc33f0340c2f0cfc3c00c403c0003c0030f0c0d
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 25024703487
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300ffc0d030bc3300c400d0003c0030f0c0d
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 25024775487
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0308ffc00c4c3d03f0cfc0003c0030f3cfc
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071
