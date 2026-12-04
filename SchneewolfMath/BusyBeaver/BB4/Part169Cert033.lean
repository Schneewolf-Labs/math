import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1315M : Machine 4 := unpackMachine4 1035901437
noncomputable def c1315tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc0f3f0fcfc0fcf03c3c3f0f0ff3c0ff303ccc3f3303f0c000303c0c3f030ff0c3ff30
noncomputable def c1315tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f030fccc3f3ff3ccfcf0ff3c303f0f33cff0f3333ccf0f3303c3c0f3f03c3f0f3f33c
noncomputable def c1315tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1315tlll c1315tllr
noncomputable def c1315tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4fffcffff03ffcfcff0cffccfff333fc30ff033fc3f3f0ccfc0f3f33cfcff3f0f3fc
noncomputable def c1315tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0343c0dcf0340c0d3c037f00d33034300d00034c00dcf0c73031030c43c31003c7300d
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c1315tlrl c1315tlrr
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c1315tll c1315tlr
noncomputable def c1315trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33730cd3c337ff0dcfc34ff0d0c334cf0dfcc340f0dccc34030d30c34330d3cc343f0d
noncomputable def c1315trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c8f032330c8c0323ff37ffcd0c0c83fcd3cf37f3cd0cf373ccd3f337fccdccf373fcd
noncomputable def c1315trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1315trll c1315trlr
noncomputable def c1315trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cccffc33ccccf3c333c0cff0333f0cc3c0e3fcc8300e33cc8c3320ccc8f3320fccb3033
noncomputable def c1315trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff33cfcffcf3ccfcff3f3cf3ccf0f3fc3cfff33cfcccff33cc3ccfcf3
noncomputable def c1315trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c1315trrl c1315trrr
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3300), c1315t⟩
theorem c1315tlll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlll.values = true := by
  decide +kernel
theorem c1315tllr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tllr.values = true := by
  decide +kernel
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1315tlll c1315tllr (by decide +kernel) c1315tlll_closed c1315tllr_closed
theorem c1315tlrl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlrl.values = true := by
  decide +kernel
theorem c1315tlrr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlrr.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c1315tlrl c1315tlrr (by decide +kernel) c1315tlrl_closed c1315tlrr_closed
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trll.values = true := by
  decide +kernel
theorem c1315trlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trlr.values = true := by
  decide +kernel
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1315trll c1315trlr (by decide +kernel) c1315trll_closed c1315trlr_closed
theorem c1315trrl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trrl.values = true := by
  decide +kernel
theorem c1315trrr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trrr.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c1315trrl c1315trrr (by decide +kernel) c1315trrl_closed c1315trrr_closed
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 1035973437
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3f7032303b0f13ff3ffc03c4cfd
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 1035981437
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdffc73f13fc4cfdc3c70fc03c4c3c00c3c3003f03f1
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333f3bfce0f38ccef33b3ce033b00e303b032fff4032003b0ce
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 1035989437
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3cecf38c0ec0c800e0338cfd03c70f103f0030f0c0c3cc3f0032
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 1035981457
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00fcc3f30f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038ccef33b03203f70fd00cb00e
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 25355845497
noncomputable def c1320tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaab1b6de7c39ce000989c2ab1b6de7c0055000989c000000006000006da91800001b6dde531ce000989c
noncomputable def c1320tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe554dbceb8555536f3ae1c554dbceb840003523281c739b6de7c39ce6db79f00000000ca0405536f3ae1
noncomputable def c1320tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1481341893104) c1320tlll c1320tllr
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab1b6ef8db1ce001be36e738006f8d8aac001be3601540db7098055376dc26aab0006f8d8002800050ec7380000e0b9ce0000382e738dbcebc6aac36f3af15638dbcebc71ce36f3af101540000e08002eda950e
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733423287025) c1320tll c1320tlr
noncomputable def c1320trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55540db717b1caedb754ee72bb6dd53aaaaedb754ec739b6ef8db9ce6dbbe362aabb6dd53958aedb754e
noncomputable def c1320trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe7380db79bb9ce0000e6e56380db79bb955376dc5ee5540db7179555376dc5ec554ddb717958e0000e6e
noncomputable def c1320trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3390074969182) c1320trll c1320trlr
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe7380db6fcd58e036dbf3c7380db6fcc007836dddfc738006db1f9ce001b6c7001eddb777c0006dbb6bfe722000369c002836dbab0000ddb520f9ce376de6e2a8e000120f9c380004832aa2000369c055001b6c7
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1481284968046) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932503985718) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b6ec00dedb76eda0db76d48000), (unpackWindows 16 3 5 0xe7398e7158e55582ab1ce571caab15aaaa555795562aa555402a80028000), c1320t⟩
theorem c1320tlll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tlll.values = true := by
  decide +kernel
theorem c1320tllr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tllr.values = true := by
  decide +kernel
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1481341893104) c1320tlll c1320tllr (by decide +kernel) c1320tlll_closed c1320tllr_closed
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733423287025) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trll.values = true := by
  decide +kernel
theorem c1320trlr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trlr.values = true := by
  decide +kernel
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3390074969182) c1320trll c1320trlr (by decide +kernel) c1320trll_closed c1320trlr_closed
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1481284968046) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932503985718) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 1035853537
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ff1ffc43f103c70f1cfc43fc03f30fc3fc00300fc33f0ffc33fc
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccfceff383ce333bccecf380cec038c0ec0c8fcdff34032003b0ce
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 1035861537
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x373f13fc7ff103c70f13ff3ffc00c43f1
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b03230c800e3f37fcdc3343cdcf34032
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfceff38c33f3383ce033b0ce333b3ce
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 1035869537
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdffc43cdcfc70f10fc4ff1c3f3ff003f33f000c03f03fc00f1
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333f3bfce0f38ccef33b3ce033b00e303b032ff34032003b0ce
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 1035909537
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e095752675bb1661499d6ec400026757150000000ca040004663281015499d6ec6ea60133ae0000a04ceaa0aa60133ae0533000266700000000180000158cc600055000999c00013ac66730a60133ae0
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe99d62ecaa38000483660e000120f0ab81335562aae04cd55aeab8133556533004cd559985000964e2a9899d7119575000964eba9800030980004eae382000a0001438002d63350ec29800030980554eb164e
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1429150368642) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x133ad63302673ac40048000), (unpackWindows 12 3 5 0x5331855eeab9557c2997530aa6330a55d402a80028000), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1429150368642) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 1035933537
noncomputable def c1325tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc03f30fc33f0ff000c03f0cfc3ff0
noncomputable def c1325tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f1cff0ffcfff30f1
noncomputable def c1325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1325tll c1325tlr
noncomputable def c1325trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec0c800ec03bffd0ff73fd3ff4032
noncomputable def c1325trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1325trl c1325trr
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1325t⟩
theorem c1325tll_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tll.values = true := by
  decide +kernel
theorem c1325tlr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tlr.values = true := by
  decide +kernel
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1325tll c1325tlr (by decide +kernel) c1325tll_closed c1325tlr_closed
theorem c1325trl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325trl.values = true := by
  decide +kernel
theorem c1325trr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325trr.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1325trl c1325trr (by decide +kernel) c1325trl_closed c1325trr_closed
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 1035941537
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f73f13fc7ff103c70f13ff3ffcf0c43f1
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b032f0c800e3ff7ffdf3f43fdcff4032
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfceff38c33f3383ce033b0ce333b3ce
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 1035949537
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1c3f3ff003f33f000c03f03fc00f1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333f3bfce0f38ccef33b3ce033b00e303b032fff4032003b0ce
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 1035973537
noncomputable def c1328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00fcc3f0ff000c03f0cfc3ff0
noncomputable def c1328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f13ff3ffc03c43f1
noncomputable def c1328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1328tll c1328tlr
noncomputable def c1328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038032cff4ffdfff7032
noncomputable def c1328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1328trl c1328trr
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1328t⟩
theorem c1328tll_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tll.values = true := by
  decide +kernel
theorem c1328tlr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tlr.values = true := by
  decide +kernel
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1328tll c1328tlr (by decide +kernel) c1328tll_closed c1328tlr_closed
theorem c1328trl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328trl.values = true := by
  decide +kernel
theorem c1328trr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328trr.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1328trl c1328trr (by decide +kernel) c1328trl_closed c1328trr_closed
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 1035981537
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1c3f3ff003f33f000c03f03fc00f1
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333f3bfce0f38ccef33b3ce033b00e303b032fff4032003b0ce
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 1035997537
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540000e094cc0000382c41499d6ec40003d23281000099d5e555752675bb1ba9804ceb800028133aa8829804ceb80055000999c0000000060000055e9180533000266700000003281
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1983800048300013abd20eeab8133556562004cd55a0ab81335562a8e000120caac267583ec414002593aea60000c26000b57a543a0a60000c2601553abf099575000964e
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x133a81339d5f57a40048000), (unpackWindows 12 3 5 0x53305562eabc157562175320a62aeac41402a80028000), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 1035845557
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccccef33b00e00cb0323038ff10fc73f103c403003f30fcc3c7ff1
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 6155845577
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ff10fc73f1ffc70fc03c70f000c00f003f30f1
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33c03cc0e333bff2cfc8ff2c03bcce
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 12555845577
noncomputable def c1333tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad7d9f9f42ab404fe7d0aad259f9f42ab5967e7d000032997940000000060000052091800000ca24600055000999c
noncomputable def c1333tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x532f3820001048ca04000512328101540000e08aad7fff9f42ab49ffe7d0aad33ff9f42ab59ffe7d00000003281
noncomputable def c1333tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733721393652) c1333tlll c1333tllr
noncomputable def c1333tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad6594ec20155f6534980028133baa2ab49653b080552594d26000b4825438002b28950e0154ca434980556594d26
noncomputable def c1333tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5567f3bea2ab5ffb3b4805527f3bea0154cfcefa8aad33eced22ab404b3b48aad532ced22ab49fb3b48aad67eced2
noncomputable def c1333tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733765783234) c1333tlrl c1333tlrr
noncomputable def c1333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1333tll c1333tlr
noncomputable def c1333trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ae813ffb3000bf6532ad5ae8009fb356baca67ecc00025948172a8e000120c00032904830001965120c000532ca1f
noncomputable def c1333trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b800964f56bb9fffecd5aefffffb3000eca658fd5aea7fffb356bb967fecd5aefd9ffb356bb4cffecd5aeb3fffb3
noncomputable def c1333trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1489990451123) c1333trll c1333trlr
noncomputable def c1333trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ae812cfd32aaecffd93caabe7ff64f2aaffffd93caabd33f64f2aae967d93caabe59f64f2aaff67d93caaba7ff64f
noncomputable def c1333trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x557feca5f01549fb297c05533eca5f01559fb297d5aeffecfd356ba9fb3f4d5aeb3ecfd356bb9fb3f4c002812ca5f
noncomputable def c1333trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1490038214611) c1333trrl c1333trrr
noncomputable def c1333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733232756303) c1333trl c1333trr
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951181290) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xffff9ffd9ffa7ffa67ff67f2cfa59f027eca67eca65944b28ca43ff667ec67d89fb2996012c651348240048000), (unpackWindows 4 3 5 0x2ab402a80028000), c1333t⟩
theorem c1333tlll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlll.values = true := by
  decide +kernel
theorem c1333tllr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tllr.values = true := by
  decide +kernel
theorem c1333tll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733721393652) c1333tlll c1333tllr (by decide +kernel) c1333tlll_closed c1333tllr_closed
theorem c1333tlrl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlrl.values = true := by
  decide +kernel
theorem c1333tlrr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlrr.values = true := by
  decide +kernel
theorem c1333tlr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733765783234) c1333tlrl c1333tlrr (by decide +kernel) c1333tlrl_closed c1333tlrr_closed
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1333tll c1333tlr (by decide +kernel) c1333tll_closed c1333tlr_closed
theorem c1333trll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trll.values = true := by
  decide +kernel
theorem c1333trlr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trlr.values = true := by
  decide +kernel
theorem c1333trl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1489990451123) c1333trll c1333trlr (by decide +kernel) c1333trll_closed c1333trlr_closed
theorem c1333trrl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trrl.values = true := by
  decide +kernel
theorem c1333trrr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trrr.values = true := by
  decide +kernel
theorem c1333trr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1490038214611) c1333trrl c1333trrr (by decide +kernel) c1333trrl_closed c1333trrr_closed
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733232756303) c1333trl c1333trr (by decide +kernel) c1333trl_closed c1333trr_closed
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951181290) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 15115845577
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4032c0cb0fc00c3c3c03f00f1
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff338c3333fcc0e3fcbff2c038cce
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 25355845577
noncomputable def c1335tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x554f75bf155d53dd6fc40000003281e7bcd9eebe3def367baf80000f48ca04aae367baf8bab8d9eebe0055000989c000000006000004de9180f7b800262715cf367baf8
noncomputable def c1335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3def0000e260154d9bf898002cde950ef7b80000e08002800050ee7bc000389b9ef4f75bf9f7bd3dd6fe6eae4f75bf9f5d53dd6fc4aae4f75bf9573d3dd6fe40550000382
noncomputable def c1335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3948500442097) c1335tll c1335tlr
noncomputable def c1335trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x397525b3e6ef5d496cf9bbdebb67b556572ed9ed55b9ebb67b55655d496cf9b95cf012df4e2aaed9ed558aae25b3f3e573c0027cdb9ef0009f36bab804b7d3aeabb67b556
noncomputable def c1335trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39ef25b3dfbf7bc96cf7efdef012d9e7000a04b679f9ef012d9e7573c96cf7ec00025b379701720025b1fdc38000483f7bc04c73c8aa380004830000d9bd20fdec80096c7
noncomputable def c1335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3981167500530) c1335trl c1335trr
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672341162) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd9ed2d9b66f025b37a40048000), (unpackWindows 17 3 5 0x7bdee7bcae7bdee5d5c2ab9ef5f9ebab97baae555fd7572ea55d402a80028000), c1335t⟩
theorem c1335tll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tll.values = true := by
  decide +kernel
theorem c1335tlr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlr.values = true := by
  decide +kernel
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3948500442097) c1335tll c1335tlr (by decide +kernel) c1335tll_closed c1335tlr_closed
theorem c1335trl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trl.values = true := by
  decide +kernel
theorem c1335trr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trr.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3981167500530) c1335trl c1335trr (by decide +kernel) c1335trl_closed c1335trr_closed
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672341162) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 1035845597
noncomputable def c1336tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812ab098de6c2aac26379b0c33098de6c0055000989c000000006000005de9180000098dde530cc000989c
noncomputable def c1336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa00014380550000382c3300000e0958646f3ae101551bceb8555546f3ae165551bceb8598646f3ae1
noncomputable def c1336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c1336tll c1336tlr
noncomputable def c1336trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30caa63754ec3300025918aaaa63754eaaaa98dd538aac263763e561800030999860000c2601551bbf09aaac0009646
noncomputable def c1336trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x661804c6f8c0028131bab561804c6f8d9838000483655404c71795860131c5e2a8e000120c00046ef483
noncomputable def c1336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465927277662) c1336trl c1336trr
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769561870) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x131b81318ddf77a40048000), (unpackWindows 13 3 5 0x6198aab055630cad5552aaacc3158632aa555402a80028000), c1336t⟩
theorem c1336tll_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tll.values = true := by
  decide +kernel
theorem c1336tlr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tlr.values = true := by
  decide +kernel
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c1336tll c1336tlr (by decide +kernel) c1336tll_closed c1336tlr_closed
theorem c1336trl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trl.values = true := by
  decide +kernel
theorem c1336trr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trr.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465927277662) c1336trl c1336trr (by decide +kernel) c1336trl_closed c1336trr_closed
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769561870) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 1099853537
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403c00c00f0c3c00f1
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038ccef33b03203370cd00cb00e
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 1099853597
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc70f100c003c03c43f1
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f338c3303ccc0e00cb032c038cce
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 21579877217
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00f0c3c30f1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce30cf00ec334032c0c8c0e
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 3659893217
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812aa74bbb6c22a9d2eedb09b2204d2f80002bb74ba80000000060000052ee180000a04d2ea26c8bb74ba8
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6455776e9355366e977450155776e93591c0009a1d00009a5dc540006e97715015400268755362697745
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98316929) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64549a5e6ea6c88000c2601549a5e6e8002800050e54d9776e344055000038264700000e08002d2ee50e
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aa6edd197e2a9813465f2aa6edd197e38380004836455ba5e6ea6c8d2ee56e2a8e000120caa9813465f
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22932978106) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457604565201) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbbb7ba5d34bbb7402694bb80048000), (unpackWindows 9 3 5 0x32388aa6554e6c8aa6c645402a80028000), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98316929) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22932978106) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457604565201) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 4939893217
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33340cf1303373330000c003300ccc000f1
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f3033cc03c300e300c8c0f2333c8330e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 10059893217
noncomputable def c1342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c3400f1033c4c00d00cc03330000c030300f0c03f30
noncomputable def c1342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf32303c8c032330c8c33233334c3cd00334c0cd03334cfcd
noncomputable def c1342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1342tll c1342tlr
noncomputable def c1342trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33cc3cf3033cf0cf33330f038330e30fc8cff20c0383f0e
noncomputable def c1342trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfcf03f330fccfcf3ff3cc03f3f0f
noncomputable def c1342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1342trl c1342trr
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1342t⟩
theorem c1342tll_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tll.values = true := by
  decide +kernel
theorem c1342tlr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tlr.values = true := by
  decide +kernel
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1342tll c1342tlr (by decide +kernel) c1342tll_closed c1342tlr_closed
theorem c1342trl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trl.values = true := by
  decide +kernel
theorem c1342trr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trr.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1342trl c1342trr (by decide +kernel) c1342trl_closed c1342trr_closed
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 11339893217
noncomputable def c1343tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15499d33637b50134cd82aac04d33636ab0134cd8015404d3360bb50134cd800000000600000532e180000a04d32a15b50134cd8
noncomputable def c1343tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaada699da901540026874002a699da901769a676a400065c328156d499d33637b52674cd80000000ca040002699715
noncomputable def c1343tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804541385944) c1343tlll c1343tllr
noncomputable def c1343tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15bdce99da92ab73a676a76adce99da92ef73a676a4002ce99da92ef69a676a55bda699da9def69a676a405dce99da9
noncomputable def c1343tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ab0133a7ddaac00269f556b0009a7d2aac04ce9f77b52699dd901549a67764bb52699dd956d49a67764aab0009a7d
noncomputable def c1343tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830522158505) c1343tlrl c1343tlrr
noncomputable def c1343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757465771433) c1343tll c1343tlr
noncomputable def c1343trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbb5013cb462ed40072d195b5001cb46ded40072d1805526998ba000a0001438002d32e50e2aac04d3ec8055268cb46
noncomputable def c1343trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ad8134566ded404ce34805d81345662ab604d159b7b500098d2ded404f2d18bb500098d256d40026348bb501338d2
noncomputable def c1343trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491697126214) c1343trll c1343trlr
noncomputable def c1343trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ab0009ff2def699d159b6ab0000ff255ac0003fc8bbda67456656f604d159b7bd8134566017699d15995bda674566
noncomputable def c1343trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa8813466755be000389f6a88009e4f55be002674ed6f8000483daac0072df8aa3800048355be000120f6a88000e27
noncomputable def c1343trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733097347966) c1343trrl c1343trrr
noncomputable def c1343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806784025958) c1343trl c1343trr
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9a6533a013402674cb80048000), (unpackWindows 15 3 5 0x1bded5bd977bdab6556c05daad6daac555b7b52b6a2ed402a80028000), c1343t⟩
theorem c1343tlll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlll.values = true := by
  decide +kernel
theorem c1343tllr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tllr.values = true := by
  decide +kernel
theorem c1343tll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804541385944) c1343tlll c1343tllr (by decide +kernel) c1343tlll_closed c1343tllr_closed
theorem c1343tlrl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlrl.values = true := by
  decide +kernel
theorem c1343tlrr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlrr.values = true := by
  decide +kernel
theorem c1343tlr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830522158505) c1343tlrl c1343tlrr (by decide +kernel) c1343tlrl_closed c1343tlrr_closed
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757465771433) c1343tll c1343tlr (by decide +kernel) c1343tll_closed c1343tlr_closed
theorem c1343trll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trll.values = true := by
  decide +kernel
theorem c1343trlr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trlr.values = true := by
  decide +kernel
theorem c1343trl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491697126214) c1343trll c1343trlr (by decide +kernel) c1343trll_closed c1343trlr_closed
theorem c1343trrl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trrl.values = true := by
  decide +kernel
theorem c1343trrr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trrr.values = true := by
  decide +kernel
theorem c1343trr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733097347966) c1343trrl c1343trrr (by decide +kernel) c1343trrl_closed c1343trrr_closed
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806784025958) c1343trl c1343trr (by decide +kernel) c1343trl_closed c1343trr_closed
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 12619893217
noncomputable def c1344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccd30f3400cd303340ccd0fcc000f1000c003300ccc00cf1
noncomputable def c1344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e0cc38c3f233fc8300e33cc8c0f2300c8cc3230cc8ccf2
noncomputable def c1344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1344tll c1344tlr
noncomputable def c1344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff33003f30f3cf3cf33f3cf0cf33330c0cf30330f0cf3f33
noncomputable def c1344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfccc3ccf0f3303f3c0f30c3f3f0f
noncomputable def c1344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1344trl c1344trr
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1344t⟩
theorem c1344tll_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tll.values = true := by
  decide +kernel
theorem c1344tlr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tlr.values = true := by
  decide +kernel
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1344tll c1344tlr (by decide +kernel) c1344tll_closed c1344tlr_closed
theorem c1344trl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trl.values = true := by
  decide +kernel
theorem c1344trr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trr.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1344trl c1344trr (by decide +kernel) c1344trl_closed c1344trr_closed
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 22859893217
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccff3033cc0fc300e303c8ccf20cc38cccd303340ccd003c4003000cc03330033c4c032
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 24139893217
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154002647400000032810001770ca0400026577152aa804cafc32aa0132bf0000000006000004aee180000a04caea29ca0132bf0
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001438055000038255380000e0b94e0000382e654995f34554e2657cd1e53800264740552657cd15654995f34794e2657cd1
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1464047016221) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5538002632b94e001ba465654002632b99500098ca5654006e91b995001ba462aa804cb8d805526578ba0154993691954e001ba46
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa881326dfa70e000120f2a88000da7a722000369e9ca0000e6ecab204c957a9cc813255ecaa800039b8aa38000483
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733501138270) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749659406) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x265702652bb80048000), (unpackWindows 13 3 5 0x729c55394e672ac9559a7299550aaa732a565402a80028000), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1464047016221) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733501138270) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749659406) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 25419893217
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300e30fc8cff2303c80fcd300c8ccf23033400f1033c43330000c0033003cc00ccd
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33f30fc3b30330ffccc0ff
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 2379901217
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c30300cc4f31
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0e30cccf203370cdc0cbcf2
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 15179901217
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb89464f405a807893d000b18c64f4055000991d000a04caaa4002ca3193d000118c9854000464c28100018931854000000328100000000602afb800018000012630a040004a32615
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57ca318cb015f894632c0578f128b32a8e000120cb578000ba7015f18c632c002c6327b2000b28c9ec8002800050e2d5e000f1740550000382000b8931ec805a80097ca
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686892629) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e07894a328c658946518c631c49800240018000), (unpackWindows 5 3 5 0xb52d5e02a80028000), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686892629) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 2379917217
noncomputable def c1350tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf0003c40cf0c33c0ccf0c03c0c0f0000c0c030003c3c0f0
noncomputable def c1350tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c43cf1cf3c4fcf1c33c4ccf10c3c730f1033c7ccf1
noncomputable def c1350tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1350tlll c1350tllr
noncomputable def c1350tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337f3f10033700cd0cfc733f1c0fc4c3f1f0fc4f3f1
noncomputable def c1350tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8fccdff3370032f33343ccd033370ccd333373ccd
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1350tlrl c1350tlrr
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1350tll c1350tlr
noncomputable def c1350trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e30c38c00ef0038300ec33c8ccf2c03c8c0f2f03cbccf2
noncomputable def c1350trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf338f0cefc3383ccefcc3830ce0cc3b330e3cc3b30ce
noncomputable def c1350trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c1350trll c1350trlr
noncomputable def c1350trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccfc3330cccf333300ccf0333ff3383033cc0ccc333
noncomputable def c1350trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30fc0c3cc30f0c03f300f00c3fc30f
noncomputable def c1350trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c1350trrl c1350trrr
noncomputable def c1350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c1350trl c1350trr
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1350t⟩
theorem c1350tlll_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlll.values = true := by
  decide +kernel
theorem c1350tllr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tllr.values = true := by
  decide +kernel
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1350tlll c1350tllr (by decide +kernel) c1350tlll_closed c1350tllr_closed
theorem c1350tlrl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlrl.values = true := by
  decide +kernel
theorem c1350tlrr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlrr.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1350tlrl c1350tlrr (by decide +kernel) c1350tlrl_closed c1350tlrr_closed
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350trll_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trll.values = true := by
  decide +kernel
theorem c1350trlr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trlr.values = true := by
  decide +kernel
theorem c1350trl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c1350trll c1350trlr (by decide +kernel) c1350trll_closed c1350trlr_closed
theorem c1350trrl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trrl.values = true := by
  decide +kernel
theorem c1350trrr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trrr.values = true := by
  decide +kernel
theorem c1350trr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c1350trrl c1350trrr (by decide +kernel) c1350trrl_closed c1350trrr_closed
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c1350trl c1350trr (by decide +kernel) c1350trl_closed c1350trr_closed
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
