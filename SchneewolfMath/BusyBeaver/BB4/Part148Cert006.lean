import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def c752M : Machine 4 := unpackMachine4 21228956577
noncomputable def c752tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58eb375c5dd2000d95237480036548c5201d71301148075c4c5c5201d7132f148075c4c000a3accc30002800030cbdd20000c32f748000180000000006000b4800018000003acc6000b48075c4c
noncomputable def c752tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x237b8eb375cbc6e3acdd7177b8eb375c5c6e3acdd700bb8eb375c046e3acdd7231b8eb375c8de23acdd72f188eb375c5de23acdd717188eb375c02e23acdd701188eb375c8c623acdd72f788eb375c
noncomputable def c752tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2297116508) c752tlll c752tllr
noncomputable def c752tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x231b806cba6046e01b2e9971b806cba6bdee001ae9977b8006ba68dee001ae980bb806cba60000001965a37b8003aa5bdee000ea940058003aa50000000ca0400056632815dee000ea940005666596
noncomputable def c752tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1759ba318008d66e8c6000159ba2ba3788eb8ba6bde23ae2e98000566e8c6bc623ae2e997188eb8ba68c623ae2e980b88eb8ba600163ae2e980088eb8ba604623ae2e997788eb8ba6
noncomputable def c752tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197826982) c752tlrl c752tlrr
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262982600540) c752tll c752tlr
noncomputable def c752trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7bd66e8c65def59ba31a37bd66e8c68c6f59ba31811bd66e8c65c6f59ba31af1bd66e8c6bde359ba319778d66e8c68de359ba31a318d66e8c6046359ba319718d66e8c6bc6359ba3180bbd66e8c6
noncomputable def c752trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c6f59ba37af1bd66e8de046f59ba37af78d66e8de02ef59ba37971bd66e8de5de359ba37a318d66e8debc6359ba378118d66e8de002359ba3780b8d66e8de5c6359ba37a378d66e8de
noncomputable def c752trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1567025374) c752trll c752trlr
noncomputable def c752trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17788eb34bb8c623acd2eef188eb34bb04623acd2ec0088eb34bb02e23acd2ed7188eb34bb5dee000d2cc0058eb349b000001d66bc005800049b8def59ba37af7bd66e8debdee000126e37b80034b3
noncomputable def c752trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c6e01d538ef1b80754e3046e01d538ef7b80759df02ee01d538d71b80754e35dee01d677e31b80759dfbc6e01d677c11b80759dfbde23acd2ec0bb80759df5c6e01d677e37b80759df
noncomputable def c752trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437543572667) c752trrl c752trrr
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613790374110) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49616971974) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3acc0018000), (unpackWindows 19 3 5 0x17bde37baef7bc6f18dd71b823702ef7bc6378aef1bc6318c5718823102e200440058000), c752t⟩
theorem c752tlll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlll.values = true := by
  decide +kernel
theorem c752tllr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tllr.values = true := by
  decide +kernel
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2297116508) c752tlll c752tllr (by decide +kernel) c752tlll_closed c752tllr_closed
theorem c752tlrl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlrl.values = true := by
  decide +kernel
theorem c752tlrr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlrr.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197826982) c752tlrl c752tlrr (by decide +kernel) c752tlrl_closed c752tlrr_closed
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262982600540) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trll.values = true := by
  decide +kernel
theorem c752trlr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trlr.values = true := by
  decide +kernel
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1567025374) c752trll c752trlr (by decide +kernel) c752trll_closed c752trlr_closed
theorem c752trrl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trrl.values = true := by
  decide +kernel
theorem c752trrr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trrr.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437543572667) c752trrl c752trrr (by decide +kernel) c752trrl_closed c752trrr_closed
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613790374110) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49616971974) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 812852577
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f13c33400f13c0c7f0313c3c4330c3cc30300c000c3f030fc033f30c
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff3330c0cff0330cccc3c3e3f0fbf03e000f8f03e030fbfc3e
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 812868577
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef034ccdf337c3100c3c3030300f1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 11052876577
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3e3c0f8f0cd3c3c7f0f1fc334f031fc0c4300c000c3f030fc03000f1
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f3cccff3330cc3c3033fc0ccfc3e030f83c3eff0f83333
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23852876577
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc003e033f830333c0c400f1000c3f0300c030f0cd
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 8492916577
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff0f803e30f8c3333f7c3103c4c0c00c3c30f033cfd
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 21292916577
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ccc00c3c303033ccc
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cff3e00f833e3cf8c33
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 812932577
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330cfccf0fd000f80f3e0cf30f031000c3f0300c03000f1
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 4652948577
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030300f1
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333cffec0f83fecffbffe
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 5932948577
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb0f133f7cfd30c7c3100c3c3030300f1
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cf00f333fffe0ffb3fe3ff8033
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 8492948577
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3e3c3f7f0fd3c3c7f031003c7f0f1fcc30330c3cc30300c000c3f030fc030f031
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cffccccf0cf0cccc3033fc0ccf3333cffbfc3e0cff83c3efc0f80c3e3f0fbf3fe
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 11052948577
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf8c3ef3f403ef0f80f1f0f4c0c00c3c30f0c4cfd
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33cfcf3f03fffe30cc3fe33fbcfe3ffbc33
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 12332948577
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff403e33f7cfd3ff7ff1f0f40f13cc7f31f3c7f3d
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccf33fff803330cfcfe0ffbf3ef0f8f3e33f8ffe
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00ff3cfff3303cf0f
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 14892948577
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03c4cfdf3f7c0c00c3c303033c31
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffffef0f83fe3ff8c33
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 16172948577
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef0f4cfdf3f7c3100c3c3030300f1
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c33
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 17452948577
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffffe0ff8ffe30cc03e33f7cfdf0c4030f0c0c0c03c7c3e
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 18732948577
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc333ffbffef0cc03e33f7cfdf0c4030f0c0c0c03c43fe
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 21292948577
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33c3fc33fe000f80f3e0c0ccf031003c4300c000c3f0300cf30f0fd
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 23852948577
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff8c33f3f40f133f4c0c00c3c30f0c403e
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 25132948577
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e33f7cfd3ff7c3100c3c3030300f1
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f33ffbffe30cccff
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 11052956577
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cf3c003e03cf830333c0c400f1000c3f0300c030f0fd
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 23852956577
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc003e03ff830333c0c400f1000c3f0300c030f0fd
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 877172577
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9bcc000e054000000328100015864a040668e19af0000b9ac1190066e559af09bcc0000a04137ab2acd80000acf3530000433cd4c04de01c32600000000180798a0000600002800040c00019ac3260137c32acd8
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9e6b07a304df0cd6d0800980007a300015822658000679a30200000022658137ab35b42000d0cf1ba66fb0e19555000cacf1ba40098e19e3d000d0cd60d4009e559e3d9bed95655541378000302
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 850614325) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8678acf070ce559866aacd735800708654aca80018000), (unpackWindows 5 3 5 0x1304df37980030000), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 850614325) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 877188577
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f8f020c0b302fc0b0cdc3c40cdc0c403030c0c0c03c7c02
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 877196577
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b00d03370cdc0c40f100c0c3030330f1
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33f30803ec0fbc33
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 877260577
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff103f73f1c3c43f13fc7cccc0c4c0c00c0c3033300f1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcf8c33f0cc33eccfb03ef00803ef0f8f3e
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 877268577
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f8fc20f0b3c2ff0b0fdc3c40fdc0c403030c0c0c03c7c02
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 877764577
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c3303c40303033c02
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 877972577
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c4f3000c0c300cc000c
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f30803e30cfc023c340cd000bf02
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 877988577
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e03c40303030c0d
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 8558244577
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00f803330cc0023008c0c00c000c03c7c02
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 21358244577
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfbf02f308302300bc023c080f13333ccc3c3003003c0c0c03303f1
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00fccf3f3ccc3f3cccc33f0cff3e0cf8f3e00cff33
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 878612577
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0323c3cbf0cd003c4f0cd3c0c8330c3cc30300c000c3f030fc033f30c
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff3330c0cff0330cccc3c3e3f0fbf03e000f8f03e030fbfc3e
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 878628577
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cc03ef337c3203c4030f0c0c0c3337c3e
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 878772577
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f032fc334f032fc037f031003c4f0cd3cc33f00c0cc30300c000c3f0303c033f30c
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3330ccccf3333c0cffc3e0c0cff0330f0fbf03e030f8303efc3c8003e3c0f8fc3e
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 878788577
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf337c3100c3c3030300f1
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 879364577
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcf833e3cf8c3300f80f1f0c8ccc00c0c0cf333c3e
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 879572577
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3300f8c33f3cbc32fccbff23f340f1333430c00c0c0c3c30032
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 879588577
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcf833e3cf8c3300fbccdf0c80f100c0c0c3337c3e
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 879652577
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3300f8c33f3c8332fccbff23ff40f133f4f0c00c0c0c0f33c32
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 8559844577
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbff2fccbcf200f8032fc300f10c300303033c0c3c33c32
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fff3f03cccf03ccf33fcccc33f3fbffef0cfcf3
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 21359844577
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f30fccff30ccc00c0c0c3c33ccc
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbff20ccbf32f3c803e
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33ccff3303ccc33fcfbcfefffbc33
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 1069124577
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330c0803e033003030300f1
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 1069284577
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80f100c0c0c0330302
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 1069948577
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40cc0f30c0c00c0c303cc0f0c
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e033430200f8c33
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 1070028577
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40fd0f30fcc00c4f0c0330f3000c0c303030ccc
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fccccf3f3ccc33f0cc33e00f8c3e3cf8f33
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 1070724577
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c43cc3f33fcc0330ccc00c0c0cf033ccc
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf30cf8f3e0cc803e30f8c33
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 12590884577
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3333ccc0f30f0c00c00f030300cc
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e00fbc3e0cf8cf203c43f10cc8ff2
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c799tll c799tlr
noncomputable def c799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc33f3fbffe00cfc33
noncomputable def c799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0fffcc00f303cf0f
noncomputable def c799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c799trl c799trr
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799trl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trl.values = true := by
  decide +kernel
theorem c799trr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trr.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c799trl c799trr (by decide +kernel) c799trl_closed c799trr_closed
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 15150884577
noncomputable def c800tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3b77d7bdefc3c3b77d001efc3c3b77d03defc3c3b77d00000c3c0000000000180000050000050c3b77d00000c243b77d0000fc3c
noncomputable def c800tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xed7bdefa5c000ed001efa5c000ed03defa5c000007bdefa4c000070012fa4c00000025efa4c0000703defa4c000077bdefa4c
noncomputable def c800tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 64068) c800tlll c800tllr
noncomputable def c800tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7bdf438200000001f4382000004bdf438201dbb7bdefa7c01dbb0000fa7c01dbb001efa7c01dbb03defa7c0000000003281
noncomputable def c800tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xed001efdbe000ed00000dbe000ed0012fdbe0000703df49b600000025f499e000007bdf499e00007001349b6000077bdf49b6
noncomputable def c800tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 43158) c800tlrl c800tlrr
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1017907288684) c800tll c800tlr
noncomputable def c800trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xed7bdf4bee000ed001f4bee000ed03df4bee0000703def6d2000ed7bdefdbe000070000f6d200007025ef6d2000077bdef6d2
noncomputable def c800trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1dbb001efebf01dbb00009ebf01dbb0000febf01dbb0000048301dbb001f8ff601dbb03df8ff601dbb7bdf8ff600011000007ab
noncomputable def c800trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32688996192246) c800trll c800trlr
noncomputable def c800trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf303def7d301db7001ef7d30001303def7d3000130012f7d301dbb7bdefebf000f3000097d301db70000f7d3000f3001ef7d3
noncomputable def c800trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3b77f7bdef7e33b77f001ef7e33b77f03def7e33b77f000007e3000137bdef7d3000f37bdef7d301db77bdef7d33b77f0000f7e3
noncomputable def c800trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32671881164755) c800trrl c800trrr
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32689061035711) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1017972194750) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x7bdef03def025ef001ef0012f0000f0000900000), (unpackWindows 4 4 5 0x1dbb000ed0000700000), c800t⟩
theorem c800tlll_closed : every (GhostNGram.checkLocal c800M c800S 3) c800tlll.values = true := by
  decide +kernel
theorem c800tllr_closed : every (GhostNGram.checkLocal c800M c800S 3) c800tllr.values = true := by
  decide +kernel
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 3) c800tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 64068) c800tlll c800tllr (by decide +kernel) c800tlll_closed c800tllr_closed
theorem c800tlrl_closed : every (GhostNGram.checkLocal c800M c800S 3) c800tlrl.values = true := by
  decide +kernel
theorem c800tlrr_closed : every (GhostNGram.checkLocal c800M c800S 3) c800tlrr.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 3) c800tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 43158) c800tlrl c800tlrr (by decide +kernel) c800tlrl_closed c800tlrr_closed
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 3) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1017907288684) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trll_closed : every (GhostNGram.checkLocal c800M c800S 3) c800trll.values = true := by
  decide +kernel
theorem c800trlr_closed : every (GhostNGram.checkLocal c800M c800S 3) c800trlr.values = true := by
  decide +kernel
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 3) c800trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32688996192246) c800trll c800trlr (by decide +kernel) c800trll_closed c800trlr_closed
theorem c800trrl_closed : every (GhostNGram.checkLocal c800M c800S 3) c800trrl.values = true := by
  decide +kernel
theorem c800trrr_closed : every (GhostNGram.checkLocal c800M c800S 3) c800trrr.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 3) c800trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32671881164755) c800trrl c800trrr (by decide +kernel) c800trrl_closed c800trrr_closed
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 3) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32689061035711) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 3) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1017972194750) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 25390884577
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00c03f03030ccc
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803ef0f8cf203c43f10cc8ff2
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c801tll c801tlr
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccffffcfc3ff3fc3f333cfcf330cff3ef3fbffef0ccff3
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 1133348577
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80cd00c0c0c03c4302
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 3756852577
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334ccf130334c0f1300c400f1033c4330c0c033300c0ccc00030cc0c00330cccc3330c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3f300f0cc3f3333cc0cc33330c03cccfe303f80cfe330f8003e300f80c3e003f83033
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 3756876577
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03e003f8c0f130334003ecc030c031000c330300c03000f1
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330fcc0cc3333033f8ccfe0c0cf3333
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 3756932577
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd0ff30c031003c43ff00c03033f0000c3303003fc033cc
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0cfcc3ff30c03c00fe03ff8003e03ff4cffd03cf83033
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 3756956577
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0cf3c3033003f80ffe0cfcc00f1303f4300c000c33030300c4003e
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 6317764577
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0008cc23f08f0c00c0c0c0c300f1
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303cf33c0ccc33cccf0f3
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 15276868577
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbc3e00f8c3e0cf80f13334c0c00c3c30f033ccd
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f33cfcf3f0ffffe30cc3fe33fbcfe3ffbc33
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 15276948577
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03fbcfd00f8c3ef0300f100c3c303030cfd
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfffff8c33f3f83fe3ffbc33
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 15276956577
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8f3efcfbc3e00f8c3e0cf8cfdf3300f1f030030f0c0c0c3333cfd
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff33ccc33f0ccffef3f83fefffbcf3
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 16556852577
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0313cc33f30c3c0c7f00c000c3f0300c030330c
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3e3c0fbf03e030fbf0cd3c3c7f0f13c334003e
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330f3f8fcfeff3fbf0feff0f800fe3c3f80cfe
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfc303f0ccccf333fcccff03f
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 16556868577
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f803e30f833e33340f1f034c0c00c3c30f0c7ccd
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f33cfcf3f0ffffe30cc3fe33fbcfe3ffbc33
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 16556876577
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00f8cf1f3c4ccdf033c3100c3c3030300f1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff3f8c33f0f80fe33fbc33
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 16556932577
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff0cfcc303f03ff80f3e003f830333c3f4f031003c4300c000c3f0300cf30003e
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 16556948577
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cfdf3f403ef0c40f100c3c303033c3d
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ff8c33
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 16556956577
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fc0fe30cc3fff3f40f133f4c0c00c3c30f0c403e
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 17837764577
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cfc0200c0c0c03c403e
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 17839364577
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80fef0f833e3cf80f1f0c8ccc00c0c0cf33003e
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fcc33f0ccffef3f83fefff8cf3
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 21677124577
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0f100c0c0c0330302
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 21678724577
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf803e30f8ff103c4cf10cc8fccf3303cc03300303033c0c3333fcc
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3fffccc3f33ffcf3f0cccf33ff80fe33f83fe30ccff3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 11501124577
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c3303c40303030302
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 11502724577
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f8cf13fc4332f333fcc00c0c0cf0300f1
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3fff3033cccf33cfcf33cf8c33f0ccff3
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 16620948577
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03fbc3d33f7cfdf0c40f100c3c303030c3d
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccfffff8c33f3f83fe3ff8c3f
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1081956577
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4c0c00c00f00fc0f0c
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc33e0c340c200f8033
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 889996577
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02030b0cdc0340cd30080f1c3c4c0c00c0c30c0c400d
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f0cc333cccc033c0cc03e330bcc2c0f8c33
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 1082036577
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80f100c0c0c033003d
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 15418308577
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf13cc40f1ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0cfc0ff03f833e3cf803f00f80c20f08ccd3034f0d3f34c3e
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 15418316577
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f133c7c0c00c3c303030c31
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfcc3e03083c200f80fe
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 15418348577
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03ff0c3f8003e3c0f803fe0030800f10c3f4300c000c0f0300c0c40fc2
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 15418396577
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0c200f803f30c40f100c3c303030cfd
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 19002244577
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10c083cc3f300f13c300cc00c03f03030ccc
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3f33fcc03f3ccc0f300f833e30cccf3
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 16698756577
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080f10f34c0c00c0cf03fc0331
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fccfe00f8c3e03f83fe
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 826796577
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0cf333fcc3033c0c00c0cf03fc0f0c
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3e3cf80fe03083c233c4ff10f3403e
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 14138836577
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0cf333fcc3033c0c00c0cf03fc0f0c
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3cf80fe33fc03e0ff40c20f08c3e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 16698836577
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c43fd0308c0c00c0cf03fc0331
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fef0f8cfef3f8ffe
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 187044577
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf830303c403030300c2
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 507140577
noncomputable def c837tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33ff03033c0c3cc3f3000c0c30f0c3cf0
noncomputable def c837tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf1ffc4c3df0c7f31f333fcc00c40f1
noncomputable def c837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c837tll c837tlr
noncomputable def c837trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80c20f0803ef3f4ffdfcf40fd33f7ffd
noncomputable def c837trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c837trl c837trr
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837tll_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tll.values = true := by
  decide +kernel
theorem c837tlr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tlr.values = true := by
  decide +kernel
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c837tll c837tlr (by decide +kernel) c837tll_closed c837tlr_closed
theorem c837trl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837trl.values = true := by
  decide +kernel
theorem c837trr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837trr.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c837trl c837trr (by decide +kernel) c837trl_closed c837trr_closed
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 763140577
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0ccc3fd33f7cfd030bc3103c4cf000c3c303033c3d
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 827044577
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf3e03f803e3fc40c20f08c3e
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 3451044577
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c03e0ccc0c200c0c0c03c4cc2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 16251044577
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7fcc03c4cf13c33f0c00c0c0cf033ccc
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf80fe0ccc03e33083c23f08c3e
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 8635044577
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc0c200c0c0c03c403e
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 21435044577
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0cf833333cc0f10308f0c00c0c0c333003e
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 123556577
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ec00fcf2c3c8cf200f8c0df0340f100c0c0cc3c40f2
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 3899596577
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f00c80f200f80f13034c0c00c3c3030c4ccd
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 10299596577
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03c803e003cfcd3034f0d3334032
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 15419596577
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0fe00fc03e03c83f230f8c0d03c4cf1f030030f0c0c0c30c4ccd
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 16699596577
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc0d3337ccdf0c40f100c3c303030c0d
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f00f803f03c8cf2f3c8c3f
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 443636577
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c803e03c40303030c3d
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 1083636577
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30cf80f200fbc3330f4fcc03c4f0c00c0c0c3330f3d
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 1339676577
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c3103c4cf13033c0c00c3c3000300cc
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f80fe033c3f200c833203c803e
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 10299676577
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff130f7fcc03c4cf13c33f0c00c0c0cf033ccc
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e3cf80fe03c83f233f4ffd0cc803e
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 2619892577
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc303c0c0cc333ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f030f8300f003c8c3cd33f34003e033340cf130334cf31330c4c331003c4cccd
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part148
