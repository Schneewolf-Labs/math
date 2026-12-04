import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2473M : Machine 4 := unpackMachine4 6153469217
noncomputable def c2473tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff000c70310fc33f000c00f0c3c0ff0
noncomputable def c2473tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc0340cdc337ff10fc73f13fc400d
noncomputable def c2473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2473tll c2473tlr
noncomputable def c2473trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380cec338cce30c800e3f37fcd00c8c0e
noncomputable def c2473trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cc00f033c033cf38fceff380f3
noncomputable def c2473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2473trl c2473trr
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2473t⟩
theorem c2473tll_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tll.values = true := by
  decide +kernel
theorem c2473tlr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tlr.values = true := by
  decide +kernel
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2473tll c2473tlr (by decide +kernel) c2473tll_closed c2473tlr_closed
theorem c2473trl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473trl.values = true := by
  decide +kernel
theorem c2473trr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473trr.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2473trl c2473trr (by decide +kernel) c2473trl_closed c2473trr_closed
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 6153493217
noncomputable def c2474tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ad8016aa82a9c0027320aa8daacaa88aa36ab2aa0aad8016aa82aa2cab2aa22a8b2acaa80000000060000032ac180000acab2aa0002daacaa8
noncomputable def c2474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550139db9545404e76e551555958b101540b562c551502d58b1000156558555b50000b2501540000a0400000032810001560ca0405555958b1
noncomputable def c2474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381290970312) c2474tll c2474tlr
noncomputable def c2474trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa8b2ac5568aa2cab1558002800050e000acab1438002daac50e54540b559b4aa280003825455565591551500008d901540b559b62a88000382
noncomputable def c2474trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5454001dd1c05500077172a9c000247e2a7000091f2ab6002559a2ad80095668aa36ab1558aa880165568aa200595594e90000483
noncomputable def c2474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732521219414) c2474trl c2474trr
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906754629) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5816ad595b558cab00048000), (unpackWindows 10 3 5 0x22ad955b8aa255462a7154e545402a80028000), c2474t⟩
theorem c2474tll_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tll.values = true := by
  decide +kernel
theorem c2474tlr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tlr.values = true := by
  decide +kernel
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381290970312) c2474tll c2474tlr (by decide +kernel) c2474tll_closed c2474tlr_closed
theorem c2474trl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474trl.values = true := by
  decide +kernel
theorem c2474trr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474trr.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732521219414) c2474trl c2474trr (by decide +kernel) c2474trl_closed c2474trr_closed
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906754629) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 6153509217
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0343f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff338033f0c8c0e333800f
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 6153573217
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156d5a5400056356950000000ca04aa70009cc801540000a0400055a3281000b7ac6aa0002b6b1aa8000b1ac6aa000046ad1800000000060000036ad180000b7ab6aa0aad8017aa8
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154001dc5caa7000091f2ab60025598002c6ad50e000b7ab54394e90000483000a000143805502f56ed2a8a0000e0805502f58b5015556d62d405556358b5015404e76e4002b6ad50e
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491695831973) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x2e0bd6b1ad5b5bd631ac5b58dead8d5adab40048000), (unpackWindows 5 3 5 0x155b2a9c02a80028000), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491695831973) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 6153589217
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c32cfc4ff1ffc40f1c3c70f000c00f0c0c43f1
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c033003cccef3c8c0ef3380cf
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 6281445217
noncomputable def c2478tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a980026ae8002800050e000a9ade2a80005eb7ab22a8a0000e0800024e93820000000060005500002810000000ca040005ea9382
noncomputable def c2478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154001d85c0001d274830001549d20c00056f5483749d7adeb294c70000483031c9adeb29d2726b7aca031d7adeb2a4e90000483
noncomputable def c2478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003333847754) c2478tll c2478tlr
noncomputable def c2478trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x197addd1d8e956f5bbb93a55bd6eec00626b774763a404d6eee4e90135bbb2a980001c7dd270000927015404d6ecc00656f5bbb
noncomputable def c2478trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d2756f595f031c04d657dd27013595f031d5bd657d8e95eb775793a40025d5d8e926b775793a49addd5e4e95eb7757
noncomputable def c2478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1711812941655) c2478trl c2478trr
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91166231) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5ba6b7adea04d6f54a4e90013549ce938000), (unpackWindows 9 3 5 0x49d263a4e9380c7154c001802a80028000), c2478t⟩
theorem c2478tll_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tll.values = true := by
  decide +kernel
theorem c2478tlr_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tlr.values = true := by
  decide +kernel
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003333847754) c2478tll c2478tlr (by decide +kernel) c2478tll_closed c2478tlr_closed
theorem c2478trl_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478trl.values = true := by
  decide +kernel
theorem c2478trr_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478trr.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1711812941655) c2478trl c2478trr (by decide +kernel) c2478trl_closed c2478trr_closed
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91166231) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 7689461217
noncomputable def c2479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4f3000c0330ccc3f30
noncomputable def c2479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c343f1c3c4cf1f3c73f1
noncomputable def c2479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2479tll c2479tlr
noncomputable def c2479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c83cdc334ccdf3373cd
noncomputable def c2479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cccef038f0efc38fce
noncomputable def c2479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2479trl c2479trr
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479tll_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tll.values = true := by
  decide +kernel
theorem c2479tlr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tlr.values = true := by
  decide +kernel
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2479tll c2479tlr (by decide +kernel) c2479tll_closed c2479tlr_closed
theorem c2479trl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trl.values = true := by
  decide +kernel
theorem c2479trr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trr.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2479trl c2479trr (by decide +kernel) c2479trl_closed c2479trr_closed
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 7689469217
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cfcc0c8300e00c3800f1000c03330300c40ccd
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 7689477217
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c32cccc80ccd33cc400f1cc0c8c031330c43330000c00c300fcc0c331
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf03c3cc0cf3333c300e0f03b33f2cc3cb3cf2cffc8030f
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 7689493217
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f1303c73330000c003300ccc0c031
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c330eccc38300e03334cccdcc0cb300e
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 7689501577
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3281000aaacab27fc000aa0000028100005000f2ca8000000000018000000966b21800000093fb2180000aa3cab27fc
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x155f01e48dd9000aa3cb35fc9000aaac9fdfc92abf63cab263d000007f643281000003cb302810000001e598152abf6acab263d
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3445895809) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2abfb3cab2ab22abfb000f2aa2000059564feaa00005966b250e2abf6000f24650154500000382000050000050e0000593fb250e
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x155f9565596f00000ac9fd9170155f01e5596f000aa000079170000501e59ac20155f01e59b560155f9564fb76000003cb35917
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 752047375461042) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23500272487897) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0xac9fd01e593cb359565501e5593fb2966b2acab23cab2000f29564f0000700000), (unpackWindows 4 4 5 0x155f000aa0000500000), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3445895809) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 752047375461042) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23500272487897) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 7817509217
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c80032cc0c80f0d03034030d0333400f130cc4cf31300c400300ccc03f30330c4000d
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf0330c3c0e0030cc0cfcffcb3cf2ccfcb3f3200ccb3332cc3c8300e
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 7881509217
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333373032033c4ccf103334c031003c43330000c00330cccc0c0f1
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330e0330cc0cfcc038030e0cccb33320c038330e
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 7945509217
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb3332cc0c800f1033373c3230cc4c031330c43330000c00c300fcc0cf31
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf00c3c0f0f3333c300e0f03b33f2cc3cb3cf2cffc80cc3
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 8073509217
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330e0330cc0cf0c03b300e00cc83332cccc8330e
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 8137509217
noncomputable def c2488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f130cc4cc3100cc4cf31cfcc00f300fcc03330000c00330cccc0c031
noncomputable def c2488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c32cc0c83c3233f34cccd30f34303230334c30d33c34c00d30fc4cff1330340ccd
noncomputable def c2488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2488tll c2488tlr
noncomputable def c2488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e0f03b3c0e0c03b33f2cffcb300e0f3c830f2cc3c83f320cccb3332cfccb3cf2
noncomputable def c2488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3333cc0cf0333c03cf0330f33cecff3b30ce0fc3b3f0ecf33800cf
noncomputable def c2488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2488trl c2488trr
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2488t⟩
theorem c2488tll_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tll.values = true := by
  decide +kernel
theorem c2488tlr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tlr.values = true := by
  decide +kernel
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2488tll c2488tlr (by decide +kernel) c2488tll_closed c2488tlr_closed
theorem c2488trl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trl.values = true := by
  decide +kernel
theorem c2488trr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trr.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2488trl c2488trr (by decide +kernel) c2488trl_closed c2488trr_closed
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 8201509217
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c03320c0380cc3003c40ccd000c03330300c73032
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 8265509217
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccb3f32cf0c80ccdcc0c8033233cc4cc3130cc43f30000c03330300c400f1
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf00c0c0cc33333c3c0e0000f3ff2cf3cb33f20c0380c03
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 8457509217
noncomputable def c2491tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43f30cfcc33330000c003300ccc00f30
noncomputable def c2491tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c4c0f1033c4cf3100cc4c33103cc400f1
noncomputable def c2491tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2491tlll c2491tllr
noncomputable def c2491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0cb30320f0c8cfcd33334c3cd0c0c8c0cd33c343f0d30c34cff130034cc0d0cc340ccd
noncomputable def c2491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2491tll c2491tlr
noncomputable def c2491trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb30f20f3cb3f320cccb33320fcc830f2
noncomputable def c2491trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0380c0e0f038300eccfc83ff2cffcb300e
noncomputable def c2491trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2491trll c2491trlr
noncomputable def c2491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3ccccf3033c0ccf00f3c0cf3ccf3b3fcecc33b330e0fc3b3f0ecf33800cf
noncomputable def c2491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2491trl c2491trr
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2491t⟩
theorem c2491tlll_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tlll.values = true := by
  decide +kernel
theorem c2491tllr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tllr.values = true := by
  decide +kernel
theorem c2491tll_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2491tlll c2491tllr (by decide +kernel) c2491tlll_closed c2491tllr_closed
theorem c2491tlr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tlr.values = true := by
  decide +kernel
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2491tll c2491tlr (by decide +kernel) c2491tll_closed c2491tlr_closed
theorem c2491trll_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trll.values = true := by
  decide +kernel
theorem c2491trlr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trlr.values = true := by
  decide +kernel
theorem c2491trl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2491trll c2491trlr (by decide +kernel) c2491trll_closed c2491trlr_closed
theorem c2491trr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trr.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2491trl c2491trr (by decide +kernel) c2491trl_closed c2491trr_closed
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 8521509217
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330e033ccc0cf0c03b300e00cc83332cccc8330e
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 8713509217
noncomputable def c2493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334ccf1303c40cf103fc403f0300c43330000c00330cccc000f1
noncomputable def c2493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c0cf3ccc3833ce3033c300ecc0383332cc0c80332cccc8330e
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c2493t⟩
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  decide +kernel
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 8777509217
noncomputable def c2494tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f1033c4ccf1003c4c33133cc4c0f1300c43f30cfcc03330000c00330cccc0cc31
noncomputable def c2494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cb3c320c0c8c3cd33f37303203334cf0d30334cc0d33fc4c00d30c34cccd
noncomputable def c2494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2494tll c2494tlr
noncomputable def c2494trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3b330e0f038300ecc03b3c0eccfcb30f2cf3c83f320cccb3332cfccb3ff2
noncomputable def c2494trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c00cf3033ccccfcff3b3cceccf3b30cecfc3830ce0f3380cf3
noncomputable def c2494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2494trl c2494trr
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2494t⟩
theorem c2494tll_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tll.values = true := by
  decide +kernel
theorem c2494tlr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tlr.values = true := by
  decide +kernel
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2494tll c2494tlr (by decide +kernel) c2494tll_closed c2494tlr_closed
theorem c2494trl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494trl.values = true := by
  decide +kernel
theorem c2494trr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494trr.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2494trl c2494trr (by decide +kernel) c2494trl_closed c2494trr_closed
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 8841509217
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33033c300e00fc80ff2033cc0ccdcc0c8c031000c03330003c40332
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 8905509217
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0cf0c0380cf300fcc0ccdcc0c8c031000c03330003c40332
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 7753517217
noncomputable def c2497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19da0000281def0785e6e36ce80f0bd001580000a0400280f0bb0000000006001bc00f09a8def003c26a00041e179b8
noncomputable def c2497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef6784f78400d9e13de106f6784f7841b600f055d0000785dc5400042f3da1ded8001fb077b600f055d
noncomputable def c2497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2497tll c2497tlr
noncomputable def c2497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd9e1764edb3a00028781bd80f064edef603c193bb428000382def70bcf7877b61e177752b0a0000e08002800060e
noncomputable def c2497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef70bbb0cf7bd9e0ac3306f70bbb0cc00d9e0ac3300010bb900c05600078176768001e05c1bd9e0ac33
noncomputable def c2497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830471292494) c2497trl c2497trr
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119658200545) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 9 3 5 0x6d9ddef60dec00db3b4ded802b00028000), c2497t⟩
theorem c2497tll_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tll.values = true := by
  decide +kernel
theorem c2497tlr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tlr.values = true := by
  decide +kernel
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2497tll c2497tlr (by decide +kernel) c2497tll_closed c2497tlr_closed
theorem c2497trl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trl.values = true := by
  decide +kernel
theorem c2497trr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trr.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830471292494) c2497trl c2497trr (by decide +kernel) c2497trl_closed c2497trr_closed
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119658200545) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 7817517217
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd303c40cf1333c4c031000c03330cccc000f1
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf00c0c3303ccc0c330ecc0c8300ecc03b330e
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 7881517217
noncomputable def c2499tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aa00f055d0000000ca040001e17715d6a8001fb0405600002810000000060000280f0bb0d53a03c2f429da0000281
noncomputable def c2499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10785e6e81ac00f09aad6b003c26a8002800060ed6a8785ddd4ac28000382ed0a0000e0b54e8000a1e
noncomputable def c2499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687767278941) c2499tll c2499tlr
noncomputable def c2499trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1e0ac530158001e05e9da000781700010bcf48f5ad1e17a4e06b403c293b5ad00f0a4e0034785e93800042ee403
noncomputable def c2499trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b50bcf58f5ad1e13d6306b50bcf58c00d1e13d63d6b4782b14c1ad42eec53d6b50bbb14c1ad1e13d63
noncomputable def c2499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115190312019) c2499trl c2499trr
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688334719418) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 9 3 5 0x6a9dd6b40d6800d53b4d6a802b00028000), c2499t⟩
theorem c2499tll_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tll.values = true := by
  decide +kernel
theorem c2499tlr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tlr.values = true := by
  decide +kernel
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687767278941) c2499tll c2499tlr (by decide +kernel) c2499tll_closed c2499tlr_closed
theorem c2499trl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499trl.values = true := by
  decide +kernel
theorem c2499trr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499trr.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115190312019) c2499trl c2499trr (by decide +kernel) c2499trl_closed c2499trr_closed
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688334719418) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 7945517217
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f2ccccb3f32cc0c800f1033373c3230cc4c031330c43330000c00c300fcc0cf31
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf03c3c0c0f00c3cc0cf0330c03030030c300eccfcb3ff20f038000f
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 8073517217
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cb3c3233cc400f103334c031330c43330000c00c300fcc0c331
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf00c0cc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 8137517217
noncomputable def c2502tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c73f30000c73330000c003300ccc03f30
noncomputable def c2502tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc40cf1333c400f1330c4c33133cc4c0f1
noncomputable def c2502tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2502tlll c2502tllr
noncomputable def c2502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc83c32cf0c8303230f34cfcdcc0c80ccd33c34c0cd33034000d300340c0d30c34cccd
noncomputable def c2502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2502tll c2502tlr
noncomputable def c2502trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b3ff20c03b3cf20fccb3f32cc3cb33f2
noncomputable def c2502trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3b30cecf3383f0ecf038330eccc3b3f0e
noncomputable def c2502trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2502trll c2502trlr
noncomputable def c2502trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3ccccf30f3cc0cfcfc0c00cf0333f330300c0c33030f00c00030c00f3003cf00c3f03
noncomputable def c2502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2502trl c2502trr
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2502t⟩
theorem c2502tlll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tlll.values = true := by
  decide +kernel
theorem c2502tllr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tllr.values = true := by
  decide +kernel
theorem c2502tll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2502tlll c2502tllr (by decide +kernel) c2502tlll_closed c2502tllr_closed
theorem c2502tlr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tlr.values = true := by
  decide +kernel
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2502tll c2502tlr (by decide +kernel) c2502tll_closed c2502tlr_closed
theorem c2502trll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trll.values = true := by
  decide +kernel
theorem c2502trlr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trlr.values = true := by
  decide +kernel
theorem c2502trl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2502trll c2502trlr (by decide +kernel) c2502trll_closed c2502trlr_closed
theorem c2502trr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trr.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2502trl c2502trr (by decide +kernel) c2502trl_closed c2502trr_closed
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 8201517217
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb3332030c80ccdcc0cb3c3233cc4cc3130cc43f30000c03330300c400f1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf0030c0cc33333c300e0f03b33f2cc3cb3cf2cffc80303
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 8265517217
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33332cfccb3032003c40ccdcf0c8cc3130cc43f30000c03330300c4cf31
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf00c0cc0cf3333c3c0e0000f3ff2cf3cb33f20c0380c03
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 8393517217
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033c033303ccf303200f340fcd0c03800f10ffc0c0310f3c000300ccc030f00cfc00ccd
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 8457517217
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c54001f2e6f150007cb9001277562c531b9dd58b1bc6e77562c559900002810000000ca062ac80eeac80000000060000280eeaa801540000a040001dd5615
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x262eab2eae378baacbab0000eab120c05500077175664001dc5e2ac800091e026203b955b3228000382bc547755994aa28000382000a000143a37880ee556
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311338485349) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3baa03b80038000), (unpackWindows 12 3 5 0x8ab378dd31bab328de204c6f15262a015400240028000), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311338485349) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 8777517217
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd303c40cf1333c4c031000c03330cccc000f1
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf00ccc3333ccccc330ecc0c8300ecc03b330e
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 8841517217
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33033c033303fc8300e00fcc0ccdcc0c8c031000c03330003c40cf2
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 2) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 8905517217
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0cf00ccc0cf300fcc0ccdcc0c8c031000c03330003c4300e
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 7689533377
noncomputable def c2510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0c3fc0c0cf030f30fcc033000c0c30ccc0cf0
noncomputable def c2510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc703d33c7cf10fc733103c70313f300310cc70f1
noncomputable def c2510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2510tll c2510tlr
noncomputable def c2510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3cc8cf23fc83fdcff4cfd03f70fdf3f4c32
noncomputable def c2510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfce033f0cf3c3bf0ef03830ecc38cce
noncomputable def c2510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2510trl c2510trr
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2510t⟩
theorem c2510tll_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tll.values = true := by
  decide +kernel
theorem c2510tlr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tlr.values = true := by
  decide +kernel
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2510tll c2510tlr (by decide +kernel) c2510tll_closed c2510tlr_closed
theorem c2510trl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trl.values = true := by
  decide +kernel
theorem c2510trr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trr.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2510trl c2510trr (by decide +kernel) c2510trl_closed c2510trr_closed
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 7689533397
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33032cf0c800f130cc4cf31033f43f0c300c43f30000c033300cc30cc31
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0303cc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 7689533577
noncomputable def c2512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3c3fc0c3cf0f0f30fcc033000c0c30ccc0cf0
noncomputable def c2512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dcfc403dc0f70f133c73313ff303103c7cf1
noncomputable def c2512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2512tll c2512tlr
noncomputable def c2512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038f0e33c8ff2303b3fd30cbcfdc3f4cfd0ff4f32
noncomputable def c2512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfce033f0cff3383ce033b0ce333b3ce
noncomputable def c2512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2512trl c2512trr
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2512t⟩
theorem c2512tll_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tll.values = true := by
  decide +kernel
theorem c2512tlr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tlr.values = true := by
  decide +kernel
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2512tll c2512tlr (by decide +kernel) c2512tll_closed c2512tlr_closed
theorem c2512trl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trl.values = true := by
  decide +kernel
theorem c2512trr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trr.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2512trl c2512trr (by decide +kernel) c2512trl_closed c2512trr_closed
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 7689533597
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f1cccc0333c000c003300ccc3333c
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333f330e3033c0ccf0c03b300e033f4ccfdcc0c8330e
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 7689541217
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0c031000c033303ccc3c031
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c300efc038c0cf3f3f7fcfdfccf40cfd0f3f73032
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 7689549217
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f733d03f73f133c7cf1c0f40f1c0c73313cc00300cc3330fcc30f1
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3cfcefc38cce033fc0e3fc8c0e3ccbcfdcff4c3233c8f0e
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 7689557237
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c4cc0c300c400f10ccc33330000c00330c0cc00c0c
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f330e0cc3f330f0c03b300e033f4ccfdcc0c8330e
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 7689557337
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c32cccc80cfd33cc400f1cc0c8c031330c43f30000c0333003030c331
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0fc3cc0cf3333c300e0f03b33f2cc3cb3cf2cffc8330f
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 7689557357
noncomputable def c2518tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a3a7fcb363b6e9ff2cd80151f92a9111db7e4aa44b76df92a91000049b2714000a03cb28000049b21800000000060000029b21800000a6c9c500001e4aa44
noncomputable def c2518tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36432810000d938a06ddb49b277401500000a040000003281b76ca6c9dd005449b2774edbbffcb36005429b2774476ca6c9dd11db49b2774
noncomputable def c2518tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725580983512) c2518tlll c2518tllr
noncomputable def c2518tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x476d2537b26ddb494dec9476dffcbaa6ddb7ff2ea901512537b26ddb00f2ea9476c7fcbaa4002c954da100007966254002b64eda1476c03cbaa6ddb1ff2ea9
noncomputable def c2518tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa828000382000a00010380547e598f5476df9663d6ddb7e598f5edbad93b764a8ec954dd9476cd937b26ddb364dec92a3ad93b767b6ec954dd9
noncomputable def c2518tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22605520585) c2518tlrl c2518tlrr
noncomputable def c2518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76890753) c2518tll c2518tlr
noncomputable def c2518trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x176a6c9ae91dda9b26ba2a3b26cacdbb6ec9b2b36000aa6c9aebb6efe4ab362a3aa6cacdbb6e9e4ab36000b26c9038a8e9e4ab362a3bf92acdbb6ea9b2b36
noncomputable def c2518trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d9e4a6d247767929b4bb6e9ffffcaedbbfffff280029e4a6d2b77726c9aebb6e8007fca000b26c9ae805dc9b26ba477726c9aebb6e80fffca
noncomputable def c2518trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3151878629050) c2518trll c2518trlr
noncomputable def c2518trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a23ffc959fb68fff2567002203c959ca889ff2567eda27fc959c05400079170001253645d1ddfe4a6d2000bf929b4805dfe4a6d2b777f929b48000364d917
noncomputable def c2518trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11db7fff977b76dfffe5deddb00ff977476c7ffe5deddb1fff9772a3ad9365bfb6eb64d96f2a3b25365bfb6ec94d96f000ad9365bd1db00ff977
noncomputable def c2518trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 747952495) c2518trrl c2518trrr
noncomputable def c2518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3151866668754) c2518trl c2518trr
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 714810382) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3fff9fff01ffffc8ff949b2536403c9b26c94dfc9479280038000), (unpackWindows 7 3 5 0x1db74a8edbb6476c02a00028000), c2518t⟩
theorem c2518tlll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlll.values = true := by
  decide +kernel
theorem c2518tllr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tllr.values = true := by
  decide +kernel
theorem c2518tll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725580983512) c2518tlll c2518tllr (by decide +kernel) c2518tlll_closed c2518tllr_closed
theorem c2518tlrl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlrl.values = true := by
  decide +kernel
theorem c2518tlrr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlrr.values = true := by
  decide +kernel
theorem c2518tlr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22605520585) c2518tlrl c2518tlrr (by decide +kernel) c2518tlrl_closed c2518tlrr_closed
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76890753) c2518tll c2518tlr (by decide +kernel) c2518tll_closed c2518tlr_closed
theorem c2518trll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trll.values = true := by
  decide +kernel
theorem c2518trlr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trlr.values = true := by
  decide +kernel
theorem c2518trl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3151878629050) c2518trll c2518trlr (by decide +kernel) c2518trll_closed c2518trlr_closed
theorem c2518trrl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trrl.values = true := by
  decide +kernel
theorem c2518trrr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trrr.values = true := by
  decide +kernel
theorem c2518trr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 747952495) c2518trrl c2518trrr (by decide +kernel) c2518trrl_closed c2518trrr_closed
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3151866668754) c2518trl c2518trr (by decide +kernel) c2518trl_closed c2518trr_closed
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 714810382) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 7689557437
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f30320c038330f300c400f1000c03330030f00cfd
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 7689557477
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c40cfd003c4c0f1033c40c3c330f03330000c00330cccc0c031
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf0cc3f330f3033f300e0cc3b3332cc0c833320c03b330e
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 7689557557
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c32cccc80cfd33cc400f1cc0c8c031330c43f30000c03330030f0c331
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0fc3cc0cf3333c300e0f03b33f2cc3cb3cf2cffc8330f
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 7689573217
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff10cfc00ff0000c0333000fc03ff0
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0c03833ce0ff38cffd333f4c3fd03ff73032
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
