import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2405M : Machine 4 := unpackMachine4 7810359597
noncomputable def c2405tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc31cccf0c03100cf03c3ccf0f0333c030f0303ccc0f03330000c00330cccc0cc3c
noncomputable def c2405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cb30f2033f4033d30cf4ccfd030f4003d300f40cf1003c4c0f1333c4cc3d
noncomputable def c2405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2405tll c2405tlr
noncomputable def c2405trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc30c0cc30030c3303ccc0c30c30f00c3003cc00c33f2cf3c803f2ccfcb3c03
noncomputable def c2405trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33cfccf0333c30cf3c33ccccf0033f330f3cc3cfc0fcf30cf00f0cc3cc0cf
noncomputable def c2405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c2405trl c2405trr
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c2405t⟩
theorem c2405tll_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tll.values = true := by
  decide +kernel
theorem c2405tlr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tlr.values = true := by
  decide +kernel
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2405tll c2405tlr (by decide +kernel) c2405tll_closed c2405tlr_closed
theorem c2405trl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trl.values = true := by
  decide +kernel
theorem c2405trr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trr.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c2405trl c2405trr (by decide +kernel) c2405trl_closed c2405trr_closed
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 7880647597
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3cccf030c00e0c38c0f03c833103c433c00c003c00c43f2
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 7883847597
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c0cc30c03f300300c3830030030c03f2300c800f2003c40030000f0033c000c8000e
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 7887047597
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c30cfcc00c00030c00c00c300038c03200fc800f1000c0033c000c8030e
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 7899847597
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c803f2fc0cb30323c0c80c32f00c800f1300cbc03c000c0c03c00cf03032
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300f0c33ff0c3cc30cf0c30330ff0030cc0f3003f0038030e3c00c30c3
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 7903047597
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c30cf0300c3003cc00c30c330038033200fc800f1000c0033c300c8030e
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 7915847597
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf2003c40cf10c3c83c3c000c003300c0f0033c
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c00cf0c33cfc0f00cf80cc33c03cf30f
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 7919047597
noncomputable def c2412t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30c33c033ecc00c30c3300c803f2000c0033c003c4c03e
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2412t⟩
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  decide +kernel
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 8235847597
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccffc3c0cf330c33e030fc0f33c80f10cc8c3c00c03300cf03f2
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 8450263597
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303733103c70f10cf0f3c00c033030f3031
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333c0f333c83f23fcbc0f
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 8450335597
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fc80f3333ccfd03c4c3d3cf4ffd
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 8450351597
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c03f2033cff00f003c4333d000c0f03c00cf0f0f2
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 8517447597
noncomputable def c2417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf303c0cf30f000c3030ccc33f0
noncomputable def c2417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf13fc40f1c3f03fccff0cf1
noncomputable def c2417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2417tll c2417tlr
noncomputable def c2417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f3bf0e303bc0e3c38cce
noncomputable def c2417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333c3f303cccf3f3ccff3
noncomputable def c2417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2417trl c2417trr
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2417t⟩
theorem c2417tll_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tll.values = true := by
  decide +kernel
theorem c2417tlr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tlr.values = true := by
  decide +kernel
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2417tll c2417tlr (by decide +kernel) c2417tll_closed c2417tlr_closed
theorem c2417trl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trl.values = true := by
  decide +kernel
theorem c2417trr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trr.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2417trl c2417trr (by decide +kernel) c2417trl_closed c2417trr_closed
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 8520647597
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb33103c70f10cf0f3c00c033030f3031
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333c0f33fc8c0e3c3bc0f
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 8523847597
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f23c038f032fc0c8c0f200cf000f1000c0c03cf00f3c032
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33ff0f3033cf300f0c3cf30f30cc3b3033fc0ccf0f3
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 8527047597
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc30cffc0ccc0333c0ccc0f3cc03bf03200fc800f1000c0033ccc0c8330e
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 8539847597
noncomputable def c2421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc800efcc8032f0cbcf2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fcf3f03c0cffccfc333ccff0ef038f0e30cc0f3
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2421t⟩
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tl.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 8555847597
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203c7c32fcc833c3cf0c3c00c0330f0f3f3c
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03ff0f033ff3303cff3ef0f8f3ef0cfcf3
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 8559047597
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203c7c32fcc833c3cf0c3c00c0330f0f3f3c
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03ff0f033ff3303cff3ef0f8f3ef0cfcf3
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 9032671217
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc03303c00e03c83f20f380cd003430d03c4030c0c003133c4032
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 9035871217
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf300cc0f03383f200383ce00c800d0c340f100c303033c40f2
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 9055071217
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d33c43f100343f000c303003c00f1
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333cc0303c83f20f38303
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 9064671217
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334032cc34c0d0c34f0d00370f133c4c3100c303003c700d
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf300c3fecff8c0f03f8ff2c0f83f203cb0f2cfcb0fe
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 9067871217
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830d00cbc3233c7cf100c303003c400d
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc03f00cc0f0ff8ffef0f8cfef3fbffe
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 9071071217
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c3fe03c83f2300c00d0c340f100c303033c4032
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 9077471217
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c3fe03c83f2300c30d0fc400d03c4030c0c03f033c4032
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 9080671217
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0ff80f20fc8c030c343f100340f100c303033c4032
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 9083871217
noncomputable def c2432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3f20ff8c0f00c800d0c340f100c303033c40f2
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2432t⟩
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  decide +kernel
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 9090271217
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d00c8c0d0c3730dc3c400d00c303103c700d
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0f0fcb3f203cb0f233c8ff2
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 9154271217
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c3730d3c3400d00c00f1c3c700d
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333f3f203cb0f20fc8ff2
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 9218271217
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb30d3c34032003700d00c00f1c3c430d
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333c0030fcb3f23fcb003
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 9509471217
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c03e03c83f2300c30d03340f100c0c300034032
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 9669471217
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430dcc34f0dc3c400d00c3c3003c700d
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccfcfc8ff203cb0f20fcb00e
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 9672671217
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d333700d0c3730d03c70f100c3c3000c400d
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccfcfc8ff203cb0f20fcb00e
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 9675871217
noncomputable def c2439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430dcc34f0dc3c400d00c3c3003c700d
noncomputable def c2439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccfcfc8ff203cb0f20fcb00e
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2439t⟩
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tl.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tr.values = true := by
  decide +kernel
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 9679071217
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3334f0d0c3730d03370f10037c3000c0c3003c700d
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33303cff200383f203cb0f2cfcb00e
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 9685471217
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc33303c00e03c83f2c038ccd0c340cd03c403030c3c300034032
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 9691871217
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf33400d00c3c3003c430d
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33303f00ef0c80f20fc8c33
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 9695071217
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333f00e03c83f230cc30d33340f100c3c300034032
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 9701471217
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0c3730d3c370f10037c3000c0c3003c700d
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0f8c33303f3f23fcb0f200c80f20fc803e
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 9704671217
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd00cb30d303430d3c370f10034c3100c3c3003c700d
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc3f8c33303cff2c0f83f203cb0f2cfc80fe
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 9707871217
noncomputable def c2446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cbf0dcc34f0d333400dc0340f100c3c30c3c430d
noncomputable def c2446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33303cff2ffc83f203cb0f2cfcb03e
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2446t⟩
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tl.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tr.values = true := by
  decide +kernel
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 9711071217
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430dcc34f0dc3c400d00c3c3003c700d
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccfcfc8ff203cb0f20fcb03e
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 9717471217
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400d0c34ccd0fc00f100c3c3033c03f1
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf30ccc0f333c0fe03c83f2c0f83fe
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 9720671217
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333400d0c34cf100c3c3003c43f1
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3fe03c83f2c0f8c33
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 9723871217
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33340320c3730d3c3400dc0340f100c3c30c3c4c0d
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30ccc0ff03f3f23fc8cf203cb0f20fcb03e
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 9794271217
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0fc8c33f0cc032f0c800d00c00f10c340f2
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 9986271257
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333c0f20fc8c33003430d00c00cc03c4032
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 9986271457
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c3700d303430d03c70f100c00fcc3f000d
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0fcb3f2c0c80f2c3c8ff2
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 10053471217
noncomputable def c2454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0fc800e30cc0cd00c800d00c00f10c340f2
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2454t⟩
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  decide +kernel
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 10085471217
noncomputable def c2455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c03e03c83f230cc30d03340f100c0c300034032
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2455t⟩
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  decide +kernel
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 9026279437
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf003cc0f000c0f20fc80c30c340f1003403c00c0c3000c40cd
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 9157479217
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00380c30c3403003c43f2
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 9173479217
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00380c30c3403003c43f2
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 9189479217
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cb0cd00c8f0d0c3730d033700dc3c400dc0c403030c003103c4c0d
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333c00f030f0c3303f00300f8003cfcb0f233c83f23fc8c03
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 9205479217
noncomputable def c2460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030c0fe0ff83c30fc83f10c343f000c00f003c403e
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2460t⟩
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  decide +kernel
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 9666279257
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd3c340cd0c3700d303730dc3c703103c4c0c00c0c3000c400d
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303f0f3003fc0fc0ccff200cc3f2c3c8cf2cfc80f3
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 9666279297
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd3c340cd0c3700d303730dc3c703103c4c0c00c0c3000c400d
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303f0f3003fc0fc0ccff200cc3f2c3c8cf2cfc80f3
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 9749479217
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff100370f13cc40f133c4031c0c733000c03303cc0c31
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcb0f23f340f233c80cdc33730d303430d3c34ccd
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3003f0f3cccc0f30fcc033c0cc3ce033b0cecf38333
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccfcf3cf0ffc3c30f303fc0fcc3f0cf
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 9781479217
noncomputable def c2464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff133c40f1c3c43f1ccc4c310cc73f000c03f03fc0f31
noncomputable def c2464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf20fc80f2cf34fcdc3c8f0d333430dc034c0dcc343cd
noncomputable def c2464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2464tll c2464tlr
noncomputable def c2464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f30ccf333c3cf3fe00cf0fe3fc80fe0ffb033
noncomputable def c2464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3ff0f033f30f303fc0f3c3f0cf
noncomputable def c2464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2464trl c2464trr
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2464t⟩
theorem c2464tll_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tll.values = true := by
  decide +kernel
theorem c2464tlr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tlr.values = true := by
  decide +kernel
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2464tll c2464tlr (by decide +kernel) c2464tll_closed c2464tlr_closed
theorem c2464trl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464trl.values = true := by
  decide +kernel
theorem c2464trr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464trr.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2464trl c2464trr (by decide +kernel) c2464trl_closed c2464trr_closed
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 9035911217
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc833f100c3400f1000c0c030303c030f1
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c30030cc0c03ce00fc8000e003380fce
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 9039111217
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd0c340f133c4ff1c3c33f000c3030ccc0331
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf0f033cccf300cf0303c83f20f38c0f
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 9045511217
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c73f003c733000c30300cc30f0
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3ce0c340320fc8c03
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 9048711217
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340f133c4ff1c3c33f000c3030ccc0331
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0f38c0300c80f20fc8f03
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 9055111217
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73f003c4cf103c30f000c3030ccc03f0
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c0cf03333c3ce0c340320fc8c03
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 9064711217
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c4cf13fc70f000c3030ccc33f0
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf300cf03333c33e3f340320fc83fe
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 9067911217
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c833f100c37f032003c4f0f1000c3c030303c3f0f1
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c0ffefc00c33030cff8f3fefc0f8f0fefc3fbf3fe
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 2) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 2) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 2) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 9071111217
noncomputable def c2472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf03333c3fe00c83f2300cff103c4cf1c3c0030c0c3330cfc030d
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2472t⟩
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  decide +kernel
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 9077511217
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cfc00f133c70f000c3030ccc03f0
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3fe0c340320fc8c03
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 9080711217
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c70f000c3030ccc33f0
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3fe0c340320fc8c03
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 9083911217
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf03333c3fe00c83f2300cff103c4cf1c3c0030c0c3330cfc030d
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 9093511217
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c0d0c34f0dccc40f100c0330c0c70f1
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc030fc8ff20038f03
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 9109511217
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32303430d3c340f100c3031ccc70f1
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc030fc8ff20038f03
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 9141511217
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34032cfc4c0d0c340f1c3c703100c00f0ccc43f1
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf300cf030fc8ff200fbc0f
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 9154311217
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cbc0320c0cb3032f0034030d000c000f130034c032
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cffc00c3303cc03f3003030c8c0f200fc8f003
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 9221511217
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03c30cf3030c000e0cc0f000f0c3c8030d030c800f1000c0c0310c03403f2
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 9237511217
noncomputable def c2481t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03c30cf3030c000e0cc0f000f0c3c8030d030c800f1000c0c0310c03403f2
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2481t⟩
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  decide +kernel
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 9269511217
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c803f2030c8030d03c3430f20c03400f100fc4c031000c000f030cc43c0d
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c33cf3fc3cfc0f3cc3f00cf3c03cc3c3c003c3f03000f833033030f0c0f
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0x3300), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 9669511217
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10fc3ff003c40f000c3c30fcc3cf0
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf30ccf33333c3f23334fcd00c830e
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 9672711217
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340f10fc7cf000c3c30fcc3ff0
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333c30e3f340320fc8c33
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 9675911217
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3400d0c34ccdf3c3ff000c3c30fcc00f1
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333cc3303c83f20c38f33
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 9685511217
noncomputable def c2486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf33333c30e00c83f230ccccd03c430df3c0030f0c3f30ffc0fcd
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2486t⟩
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  decide +kernel
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 9688711217
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1003430df3c3ff000c3c30fcc0031
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0c38c3300c80f20fc8f33
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 9691911217
noncomputable def c2488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf33333c30e00c83f230ccccd03c430df3c0030f0c3f30ffc0fcd
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2488t⟩
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  decide +kernel
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 9704711217
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c4cf13fc7cf000c3c30fcc3ff0
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf30ccf33333c33e3f340320fc83fe
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 9717511217
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc00f10fc40f000c3c30fcc3cf0
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333c33e3f340320fc8c33
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 9720711217
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf33333c33e00c83f230ccccd03c430df3c0030f0c3f30ffc0fcd
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 9723911217
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3400d0c34ccdf3c3ff000c3c30fcc00f1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333cc3303c83f20cf8f33
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 9157519217
noncomputable def c2493tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x118a1480000314850000000ce5166c8402118800000d9290002110000ce51d400000000033941d0000000000000c008462280000003000000000000031404000000e5163941d
noncomputable def c2493tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x80000ce454918a14800000e13a46285e00000c4548000000e5166c7024621c80000001c0a1791880000007020000000000c51c08021188000000a0e
noncomputable def c2493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 513535701845804802) c2493tll c2493tlr
noncomputable def c2493trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x8a14a1000000303c00000000ce50803000000516394200e21c81c0000008030084620033948568000844000365d8a207207000000200de4621c000000803
noncomputable def c2493trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x70ce51639bc84628400033925300845d000003399c00002000ce516478a179100000088cc00084400000e23b0002110ce51688ec846284000c51e4b
noncomputable def c2493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924145401367) c2493trl c2493trr
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2260518277458) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0xce51600339439458e0000ce00000c000003000000), (unpackWindows 14 4 6 0x85e4620084622118a146285e4628528a17910002114621c81c81c8000008791887887207207207000000), c2493t⟩
theorem c2493tll_closed : every (GhostNGram.checkLocal c2493M c2493S 3) c2493tll.values = true := by
  decide +kernel
theorem c2493tlr_closed : every (GhostNGram.checkLocal c2493M c2493S 3) c2493tlr.values = true := by
  decide +kernel
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 3) c2493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 513535701845804802) c2493tll c2493tlr (by decide +kernel) c2493tll_closed c2493tlr_closed
theorem c2493trl_closed : every (GhostNGram.checkLocal c2493M c2493S 3) c2493trl.values = true := by
  decide +kernel
theorem c2493trr_closed : every (GhostNGram.checkLocal c2493M c2493S 3) c2493trr.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 3) c2493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924145401367) c2493trl c2493trr (by decide +kernel) c2493trl_closed c2493trr_closed
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 3) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2260518277458) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 9173519217
noncomputable def c2494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc0370f130c40f133c4f3000c433000c0c30ccc3031
noncomputable def c2494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf20ccb33203cb0cd00c8f0d0c3730d0337032
noncomputable def c2494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2494tll c2494tlr
noncomputable def c2494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303cc0f003cf38003300c0cec33b00ecfc8ff2cc383ce
noncomputable def c2494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03c00f330cfc3c03cf0f
noncomputable def c2494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2494trl c2494trr
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2494t⟩
theorem c2494tll_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tll.values = true := by
  decide +kernel
theorem c2494tlr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tlr.values = true := by
  decide +kernel
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2494tll c2494tlr (by decide +kernel) c2494tll_closed c2494tlr_closed
theorem c2494trl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494trl.values = true := by
  decide +kernel
theorem c2494trr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494trr.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2494trl c2494trr (by decide +kernel) c2494trl_closed c2494trr_closed
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 9189519217
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f230334c03200cc8c00d000c33030003c4030d
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfccc0c30c3cc03c0c03300f83003cc00c3303
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 9205519217
noncomputable def c2496tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f130c40f10fc4ff000c43f000c0cf0cfc3031
noncomputable def c2496tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c833200cb032ccc8f0d0f3430dc034c0dcc373cd
noncomputable def c2496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2496tll c2496tlr
noncomputable def c2496trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc030c0c0030ffb3fec00f33e03f8ff20fcb3f2c0fb0fe
noncomputable def c2496trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33f00f303cfc33c0ccc3003fc0f
noncomputable def c2496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c2496trl c2496trr
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2496t⟩
theorem c2496tll_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tll.values = true := by
  decide +kernel
theorem c2496tlr_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tlr.values = true := by
  decide +kernel
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2496tll c2496tlr (by decide +kernel) c2496tll_closed c2496tlr_closed
theorem c2496trl_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496trl.values = true := by
  decide +kernel
theorem c2496trr_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496trr.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c2496trl c2496trr (by decide +kernel) c2496trl_closed c2496trr_closed
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 9829519217
noncomputable def c2497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x48e9693d8e63695a5952fd8003a2d8e62000e8b77988003a2d0013695a4f40005a56281000001b2475fb580001800000000060331580001800000000ca040004acc91d
noncomputable def c2497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3798cad2cda4bf72b4b368004cacc7ca4bf60001638004806c7ca8e632b4b368000006538200012b14e0b7988e969654bf7695a5963988e969654bf63a5a596398800058e
noncomputable def c2497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3820602354021) c2497tll c2497tlr
noncomputable def c2497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x97da56db3cc732b4ad1c00052d2b27000f695985c0004ad2b27025e000f6cc0000d924830001664920e3988074cdade634b4b3692fdd2d2cdade6201d33680038003617
noncomputable def c2497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25f4b4adbc0978074b6f7ef23a5a32f31c80038d3025f2b4adbf31cda568cb7ef3695a32f31c8074b47cc734b4ad1dfbcd2d2b477ef201d2d1f31c8e968cb
noncomputable def c2497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2180982319943) c2497trl c2497trr
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446204939482) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe96b4ac01d29694ad2959801b00018000), (unpackWindows 8 3 5 0x4bf6fde731cef318e6204bc0048000), c2497t⟩
theorem c2497tll_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tll.values = true := by
  decide +kernel
theorem c2497tlr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tlr.values = true := by
  decide +kernel
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3820602354021) c2497tll c2497tlr (by decide +kernel) c2497tll_closed c2497tlr_closed
theorem c2497trl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trl.values = true := by
  decide +kernel
theorem c2497trr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trr.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2180982319943) c2497trl c2497trr (by decide +kernel) c2497trl_closed c2497trr_closed
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446204939482) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 9858319217
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30d03c83f20034c0d00c003103c7c0d
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc0f3c3ff0ff3cc00ff0ccf33fcccc0f
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 8962335237
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf40f1c3c433dc030ccc00c0cf0f3c3ccc
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cff2ffc8ccffff43f20ff73fd3ff73f2
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 8965535277
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf70f10cf733d3333ccc00c0cf0f3c00f1
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff2c038ccf0fcb3f2cff4ffdfff4ff2
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 9013535277
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff43f2c0f80f100c0cf0333033d
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 9016735277
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc4ccc00c0cf03fc0fcc
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3fe333f0fe0ff43f2c0f83fe
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 8981535297
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f333c0ce0ff43f2c03cc3103c4cf000c0330333033d
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 9013535297
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4c313cc40f13fc0ccc00c0cf00fc0fcc
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33cccfcf3f00f0ff43f203fb30f
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 9016735297
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c4f3103c4ccc00c0cf03fc0fcc
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33cccfcf3f00f0ff43f203fb30f
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 9019935297
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333c3fd0fc80fe30c40f100c0cf0333033d
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 8991135457
noncomputable def c2507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f13ff3ffcfcf0cfcf3f0031
noncomputable def c2507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2507tll c2507tlr
noncomputable def c2507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd03cbcfd0ff4ffdfcf40fd30f7c3d0cf4cfd
noncomputable def c2507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf0ffc3cccfff38c0f333bcce3f3830f
noncomputable def c2507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2507trl c2507trr
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507tll_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tll.values = true := by
  decide +kernel
theorem c2507tlr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tlr.values = true := by
  decide +kernel
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2507tll c2507tlr (by decide +kernel) c2507tll_closed c2507tlr_closed
theorem c2507trl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507trl.values = true := by
  decide +kernel
theorem c2507trr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507trr.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2507trl c2507trr (by decide +kernel) c2507trl_closed c2507trr_closed
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 9023135457
noncomputable def c2508tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2508tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc4331fcc40f13ff3ffcfcf0cfcf3f3c31
noncomputable def c2508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2508tll c2508tlr
noncomputable def c2508trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd03cbcfd0ff4ffdfcf40fdf0f433d3cf4cfd
noncomputable def c2508trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccf0f3cfcffff8c0f33fbcfe3ff8f0f
noncomputable def c2508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2508trl c2508trr
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2508t⟩
theorem c2508tll_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tll.values = true := by
  decide +kernel
theorem c2508tlr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tlr.values = true := by
  decide +kernel
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2508tll c2508tlr (by decide +kernel) c2508tll_closed c2508tlr_closed
theorem c2508trl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508trl.values = true := by
  decide +kernel
theorem c2508trr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508trr.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2508trl c2508trr (by decide +kernel) c2508trl_closed c2508trr_closed
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 8965535477
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf733d3cf7cf1c3c4cf10cf7cfcc3f0cfcf3c0030c0c0cf003f00f1
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfff38ccfcf3bc0e0f38fceffcb3f23fcbffdcff4ffd0fc8c0e
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 9013535477
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff43f2f0f80f100c0cf033f033d
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 9019935477
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10cf4cfc00c0cf03fc0ffc
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333c3fef0f8cfef3f8ffe
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 9023135477
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff43f2f0f80f100c0cf033f033d
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 9154335497
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3dccf4f3df0f70f130f433df3f3c3c33f0cf000c3c30f3c00f1
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300cff2ffcbc030fcbffdc0cb3fdf3f43fd3ff73f2
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 9218335497
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3dccf4f3df0f70f130f433df3f3c3c33f0cf000c3c30f3c00f1
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc00fff2000fc03cfcbffd0fcb3fdf3f43fd3ff4ff2
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 9538335497
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4cfc03c403d33c0c3c00c0c30f0c3c3c
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc03303fc0ff3f43fd0cf40fd33f43f2
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 9794335497
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f130f7c3c00c3c3033c0cfc
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03fc3233f7cfd0ff43f2
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 10178335497
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7cfc03c4c3df3c3c3c00c3c3033c0cfc
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c3f2f0cfc0f0ff4ffdfcf4cfdf3f7ffd
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 8965543277
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc800e0f38cf100c00cc03c433d
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 8965543477
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f230383ce03c4cf100c303003f033d
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 9035943217
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccf00380ce0f3833d00c80f100c303033c43f2
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 9675943217
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbcfd00cbf3dccf4f3d33f7c3d33c7cf103c4030f0c3c31c3c433d
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3f383cecf3bfce33380cec33800e3fcbff2c03bcce
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 9067943217
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fffef00c3fe33fbcfe3ff83f20cf7c3233c4030c0c00f1f3c7c3e
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 9707943217
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d0cf40f100c3c30f0c4cf1
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3fef0cccfef0c83f2f0fbcfe
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 9032751217
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdfcf40fdccf7c3d0cf4f3df3c70f133c703100c303003c4c3d
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfff3b3ce3f3bc033038ff2ffc83f233cbcf2cfc83ce
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 9035951217
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbc3233cbf3dccf4f3d00cbc3df3c4c3dc3c4030c0c00f133c433d
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300cfceff3bc030f380cec33bff2cfc8ff2003b3ce
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 9039151217
noncomputable def c2526tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23be0d99cb08ef8c6672c23be672ccb08ef83cb32c23be332ccb08ef801e72c23be0d8ccb08ef8c6332c23be0003cb0000000006023b400001808ef801b32c23be658ccb0
noncomputable def c2526tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x658cab900239632ae40088d8cab98c76000ee840000d8cab90000c632ae4000006c89d0000c6322763be6739cb08ef83ce72c23be3339cb00000000ca0411d8003ba1
noncomputable def c2526tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2456290958512) c2526tlll c2526tllr
noncomputable def c2526tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x231d8d99bf10476c666fc631d8079bf10022002a3b411d8079bf104763666fc4118b32cac900239cb2b241188f2cac9046201b2b240088f2cac90022ccb2b24118e72cac9
noncomputable def c2526tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x88003db2002236336c800031953828c779ce6fc40000065382046200036a811db339bf18c76cce6fc411d8f39bf104779666fc631de599bf18c763ce6fc411de739bf1
noncomputable def c2526tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2413152541681) c2526tlrl c2526tlrr
noncomputable def c2526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282146505) c2526tll c2526tlr
noncomputable def c2526trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x118b33796e00239cde5b81188f3796e046201de5b80088f3796e0022ccde5b8000659574600239655d180088d95746002396336c80000d957460000c655d18008807796e
noncomputable def c2526trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x117006c657000e363195c11de72ce3304763cb38cc11db32ce33001c01b195c11d8d8ce330476c6338cc00380036178c76000100c11d800050f047601b38cc11de58ce33
noncomputable def c2526trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75404376430) c2526trll c2526trlr
noncomputable def c2526trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2319000365f046401e597c117672c657045cccb195c007672c6570464000d97c0070f2c657045c3cb195c003e58c657000ec63195c007318c657001d963195c007332c657
noncomputable def c2526trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4659ce597e319673965f8c643ce597c119333965f8c64cce597c119659965f8c65966597c119319965f0464366597e3190d9965f8c64c66597c1190f3965f
noncomputable def c2526trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411893069407) c2526trrl c2526trrr
noncomputable def c2526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1893254743) c2526trl c2526trr
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2333658546) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xce72cce479ce5996332366403ce72c66583cb32c6318c1b1801b00018000), (unpackWindows 5 3 5 0x463b047608c40088000), c2526t⟩
theorem c2526tlll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlll.values = true := by
  decide +kernel
theorem c2526tllr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tllr.values = true := by
  decide +kernel
theorem c2526tll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2456290958512) c2526tlll c2526tllr (by decide +kernel) c2526tlll_closed c2526tllr_closed
theorem c2526tlrl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlrl.values = true := by
  decide +kernel
theorem c2526tlrr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlrr.values = true := by
  decide +kernel
theorem c2526tlr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2413152541681) c2526tlrl c2526tlrr (by decide +kernel) c2526tlrl_closed c2526tlrr_closed
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282146505) c2526tll c2526tlr (by decide +kernel) c2526tll_closed c2526tlr_closed
theorem c2526trll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trll.values = true := by
  decide +kernel
theorem c2526trlr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trlr.values = true := by
  decide +kernel
theorem c2526trl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75404376430) c2526trll c2526trlr (by decide +kernel) c2526trll_closed c2526trlr_closed
theorem c2526trrl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trrl.values = true := by
  decide +kernel
theorem c2526trrr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trrr.values = true := by
  decide +kernel
theorem c2526trr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411893069407) c2526trrl c2526trrr (by decide +kernel) c2526trrl_closed c2526trrr_closed
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1893254743) c2526trl c2526trr (by decide +kernel) c2526trl_closed c2526trr_closed
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2333658546) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 9048751217
noncomputable def c2527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f4303d3c0f4f0f1000c3c030003c7f0f1
noncomputable def c2527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8ff3dffcf40f3d0ccf4f33dfccf43f3d
noncomputable def c2527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2527tll c2527tlr
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c30cf3c33cf00ffcf3bf003fc03c33ce3cfcbf3f200fc830f23c3cbf0f20cfc8f3ce
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2527t⟩
theorem c2527tll_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tll.values = true := by
  decide +kernel
theorem c2527tlr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tlr.values = true := by
  decide +kernel
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2527tll c2527tlr (by decide +kernel) c2527tll_closed c2527tlr_closed
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 9064751217
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f433d03c4cf100c3030f0c7cf1
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f333cffefffbc0333fbcfe33c83f2f0f83fe
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 9067951217
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3d0cf7c3233c7cf100c303003c4c3d
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffffbc03f03c3fef0f8cfef3f8ffe
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 9071151217
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d33c7cf100c303003c4c3d
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03f03cccf0ff8ffe33cbcf20fcbffe
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 9080751217
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c323ff7ffdfcf433d3cf43fd30f7cf10fc40f100c303033c7c3d
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffef00cccf0ff8cfef3f8ff2f3c83f2ffc8ffe
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 9083951217
noncomputable def c2532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf20cf4f3dfcf7cf130f40f100c303033c7c3d
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cffefffbff20fc8ff20ffbc03
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2532t⟩
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
