import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1191M : Machine 4 := unpackMachine4 24715845577
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3b300333fc80cf230fc8300e300c800f1033c4c03c000c00f3003cf030f2
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfffcfffcc3ffcf3fc03ffccffc30ffcc3fcf03f03f0c3fc30fcfc0cff
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 2955845597
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19976a748dc565c89d237199722748dc565da9d23700006a74894000000006000005228180000089d2250055000899c
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382665c044ef455974753bd1665d1d4ef440004503281015548ea791d76523a9e40000000ca055970113bd1
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024540244452) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4e9140375d93a473a8aa38000403bb32000100f2eb800864e000b48a1439d760000ca201553a4728b2ebd23a64e
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eccea747472ab289d1d1eecca2747472ab3a9d1d1caacce91d3b000b1d4e8af2eb8113a33cbaf1d4e8ceeccce91d3b
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672217643) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x523ad4e889d23a981139d2348a00040000), (unpackWindows 9 3 5 0x5d992ab3975d9972b2e75d802a80028000), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024540244452) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672217643) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 4235845597
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c80cf1300c8c0f200cf0c33c000c00330300f000f1
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0f30f3cc3cc03f30c30cc3b30030c30c0cc3
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 8075845597
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2333c8cc32033c4c03230cc8033c30cf0c03c000c00330330f000f1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c0fccc3f3cc30330c3cc3cc03f33030c30f30030f038330ecf00f30c3
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 11915845597
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf038ccf20c038c332300c8cc32303c800f100cf0c33c300f0003000cc0003c330f00cf1
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330f3303f3c0f3003c3cc3cf30f300fcc30c00c30c30f3c030c00f3003ccc0c0cc3
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 17035845597
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1fccf000f1cccf3c33c0ccf0f33c00cf0f03cfc0f0c03c000c00330f00f0c33c
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bf00eff3cbccf23f3c8300efc3cbc0f23c3cbf032f00c8f032303c8ccf2
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f30ffcc30f30ff0c30330f3cc3cc30ff0030c30ff30eccc38f30ecc00cf0c3
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff0f3fcccfff33ff3cfffc3ff30ff3c3fff33ffc0ff333f0c3fc0cff
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208959) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208959) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 18315845597
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc38ccf20c038c032003c40cf1303c8333c00cf0c33c0c0f0003000cc0c03ccc0f3333c
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333fcc0ff033ff333fcc0fc333f003fcfcc30f30f3cc33c30cf0030c30f30c30330c303f
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 20875845597
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f2303c8ccf2033c4cffc003c4c032333f00f3c303f0c03c000c0033000cf0c3fc
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffcf3ff33ffcfcff303fcccff30ff0cf0c30c30330c3f0e0c038330ecc00c3fc3
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 23435845597
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040003d0328154b800223b152e2238ac8e4b888e2b2392e00088ec95d488e2b200552238ac82dd488e2b2000022387940000000060000061e818001540022272f752238ac8
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54b8000368b92e0000da2000a000143a5c94715bf101540000e08002e1e850e2aa51c56fc657bc715ba9bdef1c56ea792bc715ba9016f1c56ea552bc715ba92def1c56ea6ea94715bf1
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745626537) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54b80447788b75010d96e95d4044778af7ba2385562dd4044778af750111de22dee88e155952ba238556e4ae88e1558aa92238e36baa400238da5c90008e36016e88e155a57ba238556
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaa404471ce5c90111c7397360021b1caada2386bfbab60021b1caa90111c7300011c3d00caa380004039736000100f92e010d96ebdd404365b952e010d96e01551c365b80028111c2b
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2574028691822) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22891527586) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x111c01118e1f87a00040000), (unpackWindows 17 3 5 0x725c54b97bde57b96f7e4aea95c05bcb92baa4554af754aea2dd402a80028000), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745626537) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2574028691822) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22891527586) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 24715845597
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0e0c038330e30fc8c0f2333c8cff2033c40f3c003c4c03c000c0033000cf0c032
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33c30c30c0cc30ff0cc0ff
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 4299893217
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33400f1033c4c00d00cc03330000c03030cc0c33330
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c330ecc00f300f303c8ccf203334cccd300c8300e
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 9419893217
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc03c300e300c8c0f20cc380cf1300340330000c03030003c400cd
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 11979893217
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03f30033003c330e303c8300e0c00c00cd00034c00d003c400300c0c00330033c4c032
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 22219893217
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd033c4c00d003343330000c0303000cc000f1
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f0cc3b3003cc0fcccf233334c032303c8300e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 23499893217
noncomputable def c1205tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aa8ebbafc32ac8352ba8a7320d4aea00028112ba8cab32bbaea29cccaeeba82ab20d4aea0002caeeba8cab2ebbaea29ccbaeeba8000aebbaea000000001800000ebb86000004aee1802ab2ebbaea0aaccaeeba8
noncomputable def c1205tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x154e001a9455654006a517995001a9450000895dc540005dc32810001775dc54055000891da7280d4afc0aaa0352bf0caa80d4afc32aa4aeebf0a728ebbafc0aaa4aeebf0a7292bbafc00000003281
noncomputable def c1205tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481669659632) c1205tlll c1205tllr
noncomputable def c1205tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x155a95dd9554e5dd7765e539775dd955955dd7765e539a95f3440555dd7765e655775dd979956a57cd10155a95f3455956a57cd15539775f3440555dd7cd15655775f3479955dd7cd1e539775f34554e6a57cd1
noncomputable def c1205tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32aa0112e36a7292bbb8d8aaa0112e362aa92bbb8db2aa3aeee36a728ebbb8db2aa4aeee36000b2bb9438002800050e000aebb943b94e6a57765e655a95dd9554e6a5776501540000e08aaa3aeee36
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483217401701) c1205tlrl c1205tlrr
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3937948248389) c1205tll c1205tlr
noncomputable def c1205trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe655a95e2e80556a578ba5655a95e2e954e22578ba5654895e2eb99522578bae538895e2eb94e5dd78bae655775e2e954e5dd78ba0155775e2e8aaa0352e36caa80d4b8da9ca0352e365655775e2e805522578ba
noncomputable def c1205trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x154e6a4da465655a93691b9956a4da46e538893691b995224da46553889369180556a4da460154893691954e5dcda46e53977369195955dcda46e539a95e2e80555dcda46e6557736919595224da46
noncomputable def c1205trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1464158484666) c1205trll c1205trlr
noncomputable def c1205trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29cc835255e2ab20d4957b2ac835255ecab32bb957a9ccbaee55e2ab32bb957a9cccaee55e2ab2ebb957954e001a8cae538006a329595001a8ca5538002232b94e00088cae654006a32b2acbaee55e
noncomputable def c1205trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29c88000d6ba7220d49b7f2a88000d6b2aa20d49b7f2a881126dfa7220449b7f2a883526dfa7232bb9b7caa8caee6dfcaa32bb9b7f2a8baee6dfa722000348caa8baee6dfa722ebb9b7caa881126df
noncomputable def c1205trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083965443) c1205trrl c1205trrr
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3938059606598) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2871723634230) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xd6a5744af775c1a9011295dcebb80040000), (unpackWindows 13 3 5 0x729c55394e672ac9559a7299550aaa732a565402a80028000), c1205t⟩
theorem c1205tlll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlll.values = true := by
  decide +kernel
theorem c1205tllr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tllr.values = true := by
  decide +kernel
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481669659632) c1205tlll c1205tllr (by decide +kernel) c1205tlll_closed c1205tllr_closed
theorem c1205tlrl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlrl.values = true := by
  decide +kernel
theorem c1205tlrr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlrr.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483217401701) c1205tlrl c1205tlrr (by decide +kernel) c1205tlrl_closed c1205tlrr_closed
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3937948248389) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trll.values = true := by
  decide +kernel
theorem c1205trlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trlr.values = true := by
  decide +kernel
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1464158484666) c1205trll c1205trlr (by decide +kernel) c1205trll_closed c1205trlr_closed
theorem c1205trrl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trrl.values = true := by
  decide +kernel
theorem c1205trrr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trrr.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083965443) c1205trrl c1205trrr (by decide +kernel) c1205trrl_closed c1205trrr_closed
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3938059606598) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2871723634230) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 24779893217
noncomputable def c1206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c340cf130034cc0d0f0c00330000c03030030c000f1
noncomputable def c1206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff233cc8c0f230fc8cc3233c3400cd300c8c332
noncomputable def c1206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1206tll c1206tlr
noncomputable def c1206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f3f03cc30c33c3cc00f3c030f038330e0fc3b3303
noncomputable def c1206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fff30fff33ff33ffcc0ffcff0f303fcf0ff30ff
noncomputable def c1206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c1206trl c1206trr
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0x3300), c1206t⟩
theorem c1206tll_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tll.values = true := by
  decide +kernel
theorem c1206tlr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tlr.values = true := by
  decide +kernel
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1206tll c1206tlr (by decide +kernel) c1206tll_closed c1206tlr_closed
theorem c1206trl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trl.values = true := by
  decide +kernel
theorem c1206trr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trr.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c1206trl c1206trr (by decide +kernel) c1206trl_closed c1206trr_closed
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 8139917217
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00c000f0c00c300e0000f3003300c8c00d0c03400f1000c00031000343032
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 14539917217
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3340ccd30034300d0cc340c31003c43330000c03030000c4000d
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f00c0cf0c33f30c3003cc00c300e0c0c833320000cf003
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 459933537
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bffd00cb0320ff73fdc0f40fdc3f4ffd
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3ce3f3bfce333bcce30380cec3383ce
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 459973217
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1368ca05d5501119b8ad5404466e00000003281015404466e14e501119b800000000600000466d180000a04466a0b5501119b8
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a88ceaa54eaa233aa92d6a88ceaa5d5aa233aa9729c88ceaa6aa72233aa901540022274002a233aa92a9c88ceaa405aa233aa9
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35862165) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d540021d1aaa70000ba2015488cdcd94e50008746000a0001438002c66d50e729c0022376aa700088dd01540000e09ca70000ba2
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14eb8000403756a044553ab5a811154e2a8e000100d4ea811154ead540021d18aa7011154e016a0445538b5a811154e
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015681873734) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732023523549) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2233022319b40040000), (unpackWindows 15 3 5 0x15ad5d5a96b553aa02d6aa7394e2a9d5aa9d5516aa539402a80028000), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35862165) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015681873734) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732023523549) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 459981217
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e300f03dc0c8c0e33c7cf100c00f1c3c403d
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 14539989217
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f3f4032c0c803dc0f40f100c3c30c3c4cfd
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3f3bfce300f0ce0f38c0ef3c800e033b3ce
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 8267869217
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdf0c00f100c303030c30f1
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc0e300c00f003b00ef334032c0c8c0e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 8267877217
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7c3000c303030c00f1
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003cc0e3337ccdc0cbc0e
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 8267909217
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8c032330c803320f0c000f1000c03030030c000cd
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f3303c030fccc0c30c30f03b3003cf00f30c3
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 8267917217
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038cc3230cc8300e003c400cd000c030300f0c0c032
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30fcc30cc00f3303c0303cc00c0c03cf00f3303
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 8267949217
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1f3c7c3000c303030c00f1
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003cc0e33f7cfdc0cbc0e
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 8267973217
noncomputable def c1218tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaaad9b66a2aa7366d9a82aaad9b66a1caab66d9a8000ad9b66a0aa7366d9a800000000600000366d180000109b4601ca7366d9a8
noncomputable def c1218tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa9c0b426a000281109a82a9c0b426a1ca702d09a82aab09b66a1caac26d9a82a9d09b66a1ca7426d9a8aa9d09b66a2aaac26d9a8
noncomputable def c1218tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740743592) c1218tlll c1218tllr
noncomputable def c1218tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155684eae40554db3ab9539536ceae55554db3ab90001368ca040004db369572aa0b426a2aaa82d09a80000000ca040002213695
noncomputable def c1218tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e5395684db555555a136d501540000e095554db36d55555684eae40554db36d5539536cdb540555a136d5
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435955706553) c1218tlrl c1218tlrr
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732965964200) c1218tll c1218tlr
noncomputable def c1218trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5555684dcd955522137360155684dcd94e55a13736555536cdcd80552213736000b09b54380554db3736539536cdcd94e52213736
noncomputable def c1218trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa7426d54e2aaad9b5539caab66d54eaaaad9b5539ca7366d54e5394005b3095550016cc22a9cd9b553aaa7366d54e
noncomputable def c1218trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435861290178) c1218trll c1218trlr
noncomputable def c1218trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa9c0b4153aaa7011054e2a9c0b41539ca702d054eaaab09b5538aa7011054eaa9d09b5538aaac26d54e72ab09b5539ca7011054e
noncomputable def c1218trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1555001686772b20002d6eaac8000b5b5394005a19c055000881f72aa0b4153aaaa82d054e2a8e000100dcac8000b23
noncomputable def c1218trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732965963086) c1218trrl c1218trrr
noncomputable def c1218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969043723598) c1218trl c1218trr
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728159502) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb5a13442736cc168011084dad9b40040000), (unpackWindows 11 3 5 0x15555caa9555aa9ce538aa72aaa539402a80028000), c1218t⟩
theorem c1218tlll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlll.values = true := by
  decide +kernel
theorem c1218tllr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tllr.values = true := by
  decide +kernel
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740743592) c1218tlll c1218tllr (by decide +kernel) c1218tlll_closed c1218tllr_closed
theorem c1218tlrl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlrl.values = true := by
  decide +kernel
theorem c1218tlrr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlrr.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435955706553) c1218tlrl c1218tlrr (by decide +kernel) c1218tlrl_closed c1218tlrr_closed
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732965964200) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218trll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trll.values = true := by
  decide +kernel
theorem c1218trlr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trlr.values = true := by
  decide +kernel
theorem c1218trl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435861290178) c1218trll c1218trlr (by decide +kernel) c1218trll_closed c1218trlr_closed
theorem c1218trrl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trrl.values = true := by
  decide +kernel
theorem c1218trrr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trrr.values = true := by
  decide +kernel
theorem c1218trr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732965963086) c1218trrl c1218trrr (by decide +kernel) c1218trrl_closed c1218trrr_closed
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969043723598) c1218trl c1218trr (by decide +kernel) c1218trl_closed c1218trr_closed
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728159502) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 8267981217
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3000c303030c00f1
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3fc7ff103f4cfd
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce303bc0e033800efff4032c0cb00e
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003cfcef3383cecf3bfce
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 8267997217
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038cc3233cc8300e003c400fd000c030300f0c0c032
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3f33c33003ccc0f03c0f3f03cc00c0c03cf00c03c3
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 14667901217
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x51ce281016f4def72005bef7bdc80000000ca0405b8f94dc80000000060331680001802aae000368005bf29bdc8
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbca6f97405c807ca450154006f974002837cca90001ca39c54000537c7150001bdf1c54b988003e35
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116974209) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa38000403000b4df22e8002ef7c8ba0172006e3c8002800050e000bbdef9740028f9476501540000e08002f28e8ba
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x163bdee5cc058f29b97301634dee5cc002ef72bc701623e524ec002f292bc7000b4dcaf1cb9880006ef
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817049503) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 758627933) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdf29be007cdef74def94d801b1f29ca380018000), (unpackWindows 5 3 5 0xb92e6202a80028000), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116974209) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817049503) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 758627933) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 14667973217
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5394005f3155555f33ab90154005f3140555f33ab90001368ca040005f3369553957cceae6aa702f99a82a9c0be66a1ca702f99a872a20002e800000000180000199b4600aa88000ba0000a0be66a00000003281
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5394002227dca380004030154002227d5550017766aa9c00015794e500177662a8e000100eaaa82f954e2aaa0be5539caa82f954e01557ccdcd94e50000382000a0001438002e66d50e2a9c0be5539ca7000055e
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2f9002f7ccf3368000), (unpackWindows 11 3 5 0x15555caa9555aa9ce538aa72aaa539402a80028000), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 14667981217
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338c0300fcc0e00cb032c038cce
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 14667997217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc8c032330c80ffd303f4ccfd33ff73ff0ccfc03ff0cfcc00030cc0c33c300cfc000f1
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfccc3f03cff3fc303f0c3fc3300fc33c303c0f3f030300c3c0e0000f3003cf00f33c3
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 21067869217
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffccec338cce300f00e303b032ff3403200380ce
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 21067877217
noncomputable def c1226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ff1c3c43f1cfc7ff1
noncomputable def c1226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1226tll c1226tlr
noncomputable def c1226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0ec0c800ec0380ce
noncomputable def c1226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce300f03f
noncomputable def c1226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1226trl c1226trr
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226tll_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tll.values = true := by
  decide +kernel
theorem c1226tlr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tlr.values = true := by
  decide +kernel
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1226tll c1226tlr (by decide +kernel) c1226tll_closed c1226tlr_closed
theorem c1226trl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226trl.values = true := by
  decide +kernel
theorem c1226trr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226trr.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1226trl c1226trr (by decide +kernel) c1226trl_closed c1226trr_closed
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 21067917217
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038cc3233cc8300e003c403cd000c030f00f3c0c032
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3fccf0cc03f330fc0f03cc00c0c03cf00f3f03
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 21067949217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43fd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccef338c03c0cb00e3ff7ffd00c8c0e
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 21067973217
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800050ead6a88ceaa4055000038253aa88ceaa400022336952a9c88ceaa5d5aa233aa90000000ca05d5501119e0ad54044678000281119a800000000600000466d180539404467800004da3281
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aac00088df0154002227dcac00088df2a8e000100dd5a811154ead6a044553958b80004032a9c0445539d550008c46ad540023118055223373672b00002e8aaac0000ba2539400231194ea811154e
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744936718) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2233022319b40040000), (unpackWindows 12 3 5 0xaab0e562b5abab553aa553ab553aaa539402a80028000), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744936718) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 21067981217
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdffc73f13fc43fdc3c7cf003c70f000c00f033c03f1
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f300c03f3f383cecf3bfce33380cec33b00ec0c800e303bcce
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 21067997217
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e0000ccc3233cc8300e003c403fd000c030f00f3c0c032
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cff3fc3300fccc3fcfc0f33c30300f3c0303c0c0fc3
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 22347845217
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc0ef038c0333c7cf100c00f1c3c7032
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 715853537
noncomputable def c1233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1c3f03fccff30f1
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1233tll c1233tlr
noncomputable def c1233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038fcdf3343cdcf37fcd
noncomputable def c1233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff3bcce033b0ce33383ce
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1233t⟩
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tll.values = true := by
  decide +kernel
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tlr.values = true := by
  decide +kernel
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233trl.values = true := by
  decide +kernel
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233trr.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 21195877217
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf37ff10fc73f13fc4ccd
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333b00e00cb0320038c0e
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcc33cf38fceff3b03f
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 715893237
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccc0e333b0323334032c0383f103c70f10c30030f0c00f0cc333f1
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 715893257
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccccdc0c8c0ecc300f100c3c300c330f1
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
