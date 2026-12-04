import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1445M : Machine 4 := unpackMachine4 12227063447
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc4031c0c4ffc33f3cfcfff0fc03303cc03c000003003c00fc03fc0
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf370cdf337f0dcc34f0d0337c0dc034c0dcfc40f1c3c43f1003430d
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1445tll c1445tlr
noncomputable def c1445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccccc3300cf033f0ccff20fcb3f233cbfcd03cb0f2f3cbff2
noncomputable def c1445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3ff0fcc3cf0f0f3fc0fc03cc0fffcc3f3cfccff3003c30f
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trl.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trr.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 14787063447
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f333cbcf20fff031f037cfc0000cfc00c40f2
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 16067063447
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc0d3337ccd00c70310000cfcf3f300d
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff333cbcf20fcfff3
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 18627063447
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23037c0d03c80310003c0033f3031
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 21187063447
noncomputable def c1449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff30ffc33ff3cffc3c3f3f0fc0000030fccc3f00ffc
noncomputable def c1449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334f00dfc034c0cdc00c7c0313fff3fffc000c7000d
noncomputable def c1449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1449tll c1449tlr
noncomputable def c1449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc0f23c3cbf0f2003cb00f2ccf34f3cdfcf34c0f2
noncomputable def c1449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc33ffccffcf3ffccfccf3f330fcfc3f30cfcff3f3
noncomputable def c1449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1449trl c1449trr
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1449t⟩
theorem c1449tll_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tll.values = true := by
  decide +kernel
theorem c1449tlr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tlr.values = true := by
  decide +kernel
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1449tll c1449tlr (by decide +kernel) c1449tll_closed c1449tlr_closed
theorem c1449trl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trl.values = true := by
  decide +kernel
theorem c1449trr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trr.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1449trl c1449trr (by decide +kernel) c1449trl_closed c1449trr_closed
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 22467063447
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30cffc00f200f340fcd3c3c8000d3c03400310000030fcf00c400cd
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 25027063447
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cd033700df0370cdc0c7ffc00c7cfc0000cfc3ff000d
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3fcfff3cfffcf20fcf0f2ff340f233cb3f3
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 710271447
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00dfc0c4f00d0c0c40031c00c73031cc3f3f03c0c3f3003c00000003cf00f3f0fc
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3f0fccf3f300fccf0f3fc3cf03f33c33b00cef033bc0f2003cb00f20033bf0ce
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 713471447
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00dc00cbf03130037c00d0c3f0003100003303cfc0f0f031
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc0f33c3cff0f33c33bf0ce003c830cecc338c0f3
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 726271447
noncomputable def c1454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf0cfcf0f033c3cf0f00fc03c000000c000c00c3c
noncomputable def c1454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d3fc7ff10037f3133c40313ff3ffcf0c7cf1
noncomputable def c1454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1454tll c1454tlr
noncomputable def c1454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3b0cec3cb3f2c038332ccc8032f337fcdc0c80f2
noncomputable def c1454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33f3bfcef3383cecf380f3
noncomputable def c1454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1454trl c1454trr
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1454t⟩
theorem c1454tll_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tll.values = true := by
  decide +kernel
theorem c1454tlr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tlr.values = true := by
  decide +kernel
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1454tll c1454tlr (by decide +kernel) c1454tll_closed c1454tlr_closed
theorem c1454trl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454trl.values = true := by
  decide +kernel
theorem c1454trr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454trr.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1454trl c1454trr (by decide +kernel) c1454trl_closed c1454trr_closed
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 729471447
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0df3f00310003c3c33f3c31
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcfcce03cb0f23338cf3
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 732671447
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x99b2ccad900000114e0809980acad900000008a0409980027150266cab2b64004d99699c4ce200026b0004959699c00000000400004804599c0013565a6727198000281
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32c74830266002e2ec004959664e00135655938004d99564e0000229d20c09980acb464ce2001593800032acb2600016658e09337000058a0000cb32c98004959564e
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89744258) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5996ab2c565accad5952b2acb3195600ac008a00140010000), (unpackWindows 4 3 5 0x26699c40048000), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89744258) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 758271447
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0df0c7ffc00c7c0d0ff0cfcf3f3cc00000cc0f0f0ffc
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf3f3f8cf30fcf0f2c0fb0323337ccd03c8cfe
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 761471447
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcdf3343cdffc43f13fc7c0d33c4031f0c4cfc0003c3c3ff3cf1
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf33ff83fecffbffe33f80fec3f83f2c0c80f2c0fbcfe
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 707079447
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0034f00dc00c4000dc003730fcfc3f330000000030000c3f00031
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f3c0fcfc3f3000cf0033003cb00f2f03cbc033
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 713495447
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383f3c037c0d03c8031f0c4c3c0000c0033f000d
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 726295447
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3133c4ffc00c7c310cf0f3c000030030f0cfc
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0fcc0f233383cefc37ccd3fc7ff1f037fcd
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 729495447
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383f30c37f0d03cbc31fcc4cfc0000c3c00c7c0d
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 732695447
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7c31fcc7cf133f0ffc0000c3c3cf0031
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f300c80f2fc37ccdff3430e
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 758295447
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3133c7c313ff00310cc4f3c33f0c3c00003c00cf03fc
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcccfeff340f20ff8ccdf337c0d3fc7ff1fc34fcd
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 761495447
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4031f0c7f313cf0cfc000030030f0ffc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c8cfe3ff83cdf037f0df337fcd
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 764695447
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff100c7c31f3c4cfc0000c3c3cf0ffc
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f2f337fcd03c8cfe
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 707103447
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc0d03c800d0000cfc00c4c0d
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 710311447
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0fcfc0d03c8c0e33f0031000300000f0c31
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 726311447
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0fcc0f2f037f0d303803130c403c000030033f0f31
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 729511447
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x37c0dfcc7cf1ffc4ffc00c4f3c0000c3c33f3c31
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf0e3338fce00c80f2fc37ccdff34c0e
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 732711447
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0dfcc7cf1ffc4ffc00c4f3c0000c3c33f3c31
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf0e3338fce0038c0eff3403203c830e
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 742311447
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034031f0c400d30f3c3c0000c00f000cfc
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333fbcfe03ccc3e00c80f200fbc3e
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 751911447
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330fcfc3e00f8c3e30ccc0df034cfc0003c0000c40f2
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 758311447
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f83f303c8f0dfc3403e30340310cc40fc00000c033f3c0d
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 761511447
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0dfcc7cf1ffc4ffc00c4f3c0000c3c33f3c31
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0cc80f2f3343cdff34c3e
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 764711447
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f330f80f20fc8f3ef337c0dfc34ffc0000cfc00c7fcd
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 3267119447
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037031ccc400d3300cfc0000c003c00031
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc3f3303ccf2fc340cd03c8033
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 5827119447
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf2f3c80f23037c0dc3c800d00c703133f00003003c00f3f300d
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cff03c0cf0f3f00fffcc00fcfccc33f0cc3f33fccc0f
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 9667119447
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200cc3f300c400d0000c0033f3c0d
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 12227119447
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0f200cc3f300c400d0000c0033f3c0d
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 14787119447
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc033f0340f20fcc0310037c000000c0033f0c0d
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 18627119447
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc3f330cfc3300fcc0df034cfc0003c0000c40f2
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 21187119447
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03c8f0dfc343f330340310cc40fc00000c033f3c0d
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 22467119447
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc3330fcc0f2fc340cd00cfc0d00c400d33000003000f0033f030d
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 25027119447
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330ffc0d0000cfc00c40f2
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 707135447
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc3d03c80310003c0033f0c3d
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 726343447
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf100c7c31fcc7f3c33f033c00003003cf0ffc
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f3bffd03cbf3dffc7c3df3f4cce
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 729543447
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3d33c7cf13fc7c310cc4ffc0000cfc00c7f31
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fcfcce0f38fcefff40f23cf7f3df3f4cce
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 732743447
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7ffdf0f7cf1ffc7f3df0c4ffc00c4f3c0000c3c33f3f31
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce333bcceff3830e3c38c0e03c800ef03bf0e
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 758343447
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83f303c8cfdf3f4cfef0c7ffc00c43fc0000cfc3ff3c3d
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 761543447
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83f303c8ffdfff4cfef3f7c3d33f40310000cfcf0c43fd
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 764743447
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfe0fc8cfe0ffbffdf0f7cfd00c400033f0ffcf0c40f2
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 3267151447
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0c8f03dc00f7c03dfc0f40031c00c730fc0000030fcfc3f0003d
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33f00cffcfcc00cff033f03f3f0fcfc0f2003cb00f200fccf3f3
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 5827151447
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2f0cbc3d30c80f200f4031c0c4cfc0000c00f3f303d
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03cff30fcf3f3ffcf0cf
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 9667151447
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf23c3c8ff3d03cf43f3dfc0c80f313c0f43cfc0000030fc000c4333d
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf3ff3c33cf00fccf0cf03f3c3ff23ffc8f3f23f3c833f2fcfcbfff2
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 12227151447
noncomputable def c1496tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31000f43fc00c3f03cfc0c3003cc00000030000f00033c0
noncomputable def c1496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f332ffccbf0320f0cbfc3203cf4ff3d3f0f4033d3ccf43032
noncomputable def c1496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1496tll c1496tlr
noncomputable def c1496trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33303ccc3ff2fffc80033ff3c833f20c3cbf0f20f3cbf3f2
noncomputable def c1496trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c03cf3cf3c0fcf0033cf0cf0303c330f0fc3cfccf
noncomputable def c1496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1496trl c1496trr
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1496t⟩
theorem c1496tll_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tll.values = true := by
  decide +kernel
theorem c1496tlr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tlr.values = true := by
  decide +kernel
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1496tll c1496tlr (by decide +kernel) c1496tll_closed c1496tlr_closed
theorem c1496trl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496trl.values = true := by
  decide +kernel
theorem c1496trr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496trr.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1496trl c1496trr (by decide +kernel) c1496trl_closed c1496trr_closed
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 16067151447
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03c83f333ffc3d0000cfc00c7c32
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 18627151447
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3f303cbc33f0fcc3df0f4cfc0003c0000c7c32
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 707159447
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0f40f2f0cc0310003c0033f0c3d
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 707175447
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3c83f300c400033f3c3d
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 707183447
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc83f3fff43fd3ff40f233f43f1f0f4ffc0000cfc00c7cfd
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 726391447
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc403133c4cfc00003000cf0ffc
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce3f380f2fcf7cfdfff4cce
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 729591447
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fcf40f2333bc3d0000cfc00c433d
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 732791447
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7c31fcc7cf133f0ffc0000c3c3cf0031
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f300c80f2fcf7cfdfff430e
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 758391447
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d00c4331f0f43fc00003c033f0ffc
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff80f2f3f4ffdfff4cfe
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 761591447
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f2fff40f233fbc3df3f4ffc0000cfc00c43fd
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 764791447
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcccfe03c83f20ffbc3df3f4ffc0000cfc00c7ffd
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 16067199447
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03c83f300c400033f3c3d
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 18627199447
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0fc3f330fc0ff03c8c3df0f4cfc0003c0000c7c33
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 21187199447
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d00c4331f0f43fc00003c033f0ffc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0f2f3f4ffdfff43f3
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 22467199447
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff40f20fcfc3df3f4ffc0000cfc00c43fd
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 25027199447
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff03c83f333ffc3df3f4ffc0000cfc00c7ffd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 9670247467
noncomputable def c1513tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0c03c00cf0c33cf3303c3c000003c000f0303cfc0
noncomputable def c1513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c80f310fcc4ff313c0c433310c3f03cfc000c4f331
noncomputable def c1513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c1513tll c1513tlr
noncomputable def c1513trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03b33f20ffcb3ff20f3cb3cf20c3cb30f2033c833f2
noncomputable def c1513trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf0f33803f33fc3830ce03338c0cf
noncomputable def c1513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c1513trl c1513trr
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c1513t⟩
theorem c1513tll_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tll.values = true := by
  decide +kernel
theorem c1513tlr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tlr.values = true := by
  decide +kernel
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c1513tll c1513tlr (by decide +kernel) c1513tll_closed c1513tlr_closed
theorem c1513trl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513trl.values = true := by
  decide +kernel
theorem c1513trr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513trr.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c1513trl c1513trr (by decide +kernel) c1513trl_closed c1513trr_closed
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 22470247467
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff03f3803f33c03b3032003c830ce3c0c403fc000c4c03c00003c0000c3f033f1
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 1993447467
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03103cb0f233f3cfc00000fcc3f0031
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff3303bc0e0fcfff3
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 8393447467
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc7cff1030c7cc31f3cc43cfc000c40f3c000000f000c3f3c031
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c3fcf3fc3803f30cf3cfff23c03833f23c3c8fcf20ffc8fc0e
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 14793447467
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f3f3cbc0e0fff03103cbcfc0000cfc00c4cf2
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 8396647467
noncomputable def c1518tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26603baf5133ae72e9ac00127cb9b30004e72e6cc0012e116670000672eba400000000400000672e1000012011667133a80009ac
noncomputable def c1518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x99e5c28164ce00001629338672e58a0266000a058000004538200000008a0400065c22819d660000e080003845382
noncomputable def c1518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41313037268) c1518tll c1518tlr
noncomputable def c1518trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x133be739cba025b9ce72ea759e739cba002f9ce72e800b9f39cba025a03e72e80969f39cba9d667ce72e933b9f39cba
noncomputable def c1518trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x99e73975f4ceb9ce5d3c09980f975f00019ce5d7c099e5cbac300127ce5cdc004e7397370266002eb0d33a800774f
noncomputable def c1518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9073795) c1518trl c1518trr
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321641999546) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339c9f3901f39cb8003b845008b97080010000), (unpackWindows 4 3 5 0x4cea04cc0048000), c1518t⟩
theorem c1518tll_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tll.values = true := by
  decide +kernel
theorem c1518tlr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tlr.values = true := by
  decide +kernel
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41313037268) c1518tll c1518tlr (by decide +kernel) c1518tll_closed c1518tlr_closed
theorem c1518trl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trl.values = true := by
  decide +kernel
theorem c1518trr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trr.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9073795) c1518trl c1518trr (by decide +kernel) c1518trl_closed c1518trr_closed
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321641999546) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21196647467
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cbc0323c0c800313cff3f3fcc00c833fc30ff3c3fc0c3f00000cc0f3f03c00ff333fc
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3ff30ff3c3fc03f33c3cff0f30c3fcc0f33c33bf0ce0c338c00ef0038f00ecc33bc0f3
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 719863467
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f300fccf3f3fc03bc0f23c03bc033f00340031c00c430fc000033000fc3f000f2
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 719879467
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003400f2c00c4000dc003730fcfc3f330000000030000c3f00031
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f3c0fcfc3f3000cf0033f03c8f00efc03bc033
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 719935467
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3003c8f00ef00cc00310000330000c3f3c03d
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 719959467
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303d000c7c03d0c0f7f0000000330003c00030fc
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf033fc0cfc033fc0f400f23c03b3033
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 8406247467
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c8ffc00c7c320cf0f3c000030030f0cfc
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3ffce0fccccff03bf0ef3c8ff2ffcbcce
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 10966247467
noncomputable def c1525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccff03830efc3bc32fcc8cfc0000c3c00c40f2
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  decide +kernel
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 21206247467
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3203c83313ff0031f0c8f3c33f0c3c00003c00cf03fc
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f33f3bfce33fff0e333bff2f3c8ff2f03bcce
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 23766247467
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8031f0cbf323cf0cfc000030030f0ffc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff383f333ffcceffcbc0efc383ce
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 729455467
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0fcfc0e30340f2fc3803130c7300000300033f0331
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 729479467
noncomputable def c1529tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f0fcfc3f030fc000003000cc00330fc
noncomputable def c1529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc037300d3c037c00d00037000d30034300d
noncomputable def c1529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1529tll c1529tlr
noncomputable def c1529trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc0033c00ccf00ec03c8c0f2f03cbf00e
noncomputable def c1529trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c1529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c1529trl c1529trr
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1529t⟩
theorem c1529tll_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tll.values = true := by
  decide +kernel
theorem c1529tlr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tlr.values = true := by
  decide +kernel
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1529tll c1529tlr (by decide +kernel) c1529tll_closed c1529tlr_closed
theorem c1529trl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trl.values = true := by
  decide +kernel
theorem c1529trr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trr.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c1529trl c1529trr (by decide +kernel) c1529trl_closed c1529trr_closed
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 729503467
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f2f03800d0000cfc00c4c0d
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 729511467
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc00ef038c0d0000cfc00c40f2
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 729535467
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f2f0380310003c0033f0c3d
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 729543467
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7f3133c7cf100c7c310000cfc3ff0331
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fcfcce0f38fcef03bf0e0cf4f3d03c8cce
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 729559467
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2f03bc3300c4c3d0003c0033f3c3d
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 729575467
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc383f3f0380f23038f0e00f40310cc40fc00000c033f0c3d
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 729583467
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef0380f20fcbf0e3cf43f130f4ffc0000cfc00c40fd
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 729591467
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0efc380ce0cc4c3d0000cfc00c40f2
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 8412647467
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2fcc8032f0c80f23ff0f3c33f0c3c00003000cf0031
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c3f3ff380f3333cf0efc38c0effc800ef03bcce
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 21212647467
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbf3200cbc3203c83fc3ff0f3c0000c3c33f0031
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0f33f3bfce0fcff0e333830e303bc0e3c3bcce
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 8415847467
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033ff0e03cbc0e0fcc03130c803c000030033f0f32
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 21215847467
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc3bc0e3c383f303c80310cc40fc00000c033f0c0e
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 742279467
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d3c034000d000c70031c003430fccc3f33000000003000fc003f0fc
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcf03f3f00cc03f3f0fcff03e000cfc0f2003cb00f23c0fb0033
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 742303467
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0d03cbc3e00c400d0003c0033f0c0d
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 742335467
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0f40f2f0f80310003c0033f0c3d
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 742359467
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2f0fbc3300c4c3d0003c0033f3c3d
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 742375467
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f83f3f0f40f230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 745455467
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83f303f80f2f0f8cfe3034c31f0c4cfc000300000c7c0d
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 745479467
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03400f2c0037f03100037c00d000c730fcfc3f330000000030000c3f30031
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcf03f3f00cc03f3f0fcff0fe000cff03ef03c8f03e3c3fb0033
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 745503467
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f303cbc3e33f800d30340310000cfcf0c7c0d
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 745511467
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0fccc3ef0f8cfef0c7c0d0000cfc00c40f2
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 745535467
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f303cbc3e33fbc3130f4cfc0003c0000c7c3d
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 745543467
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3e33fbcfef0c7c3d0000cfc00c40f2
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 745559467
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330fcccfe03cbc3ef3fbc3130f4cfc0003c0000c7c3d
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 745575467
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0fcc0f2f0f8cfe00c7c310000cfcf3f3c3d
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 745583467
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f40310000cfc3ff3c31
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333fbcfefff83f23ff7ffd03cbc3e
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 745591467
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3e33fbcfef0c7c3d0000cfc00c40f2
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 8428647467
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf200c7c32fccbf3c33f033c00003003cf0ffc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fcfefffbc3e3fcbff2fcf83f3
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 21228647467
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33f83f3f0cbffc00c43fc0000cfc3ff00f2
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 751879467
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c037f00dc0037003100037c00dfc3f030fccc3f33000000003000fc0000031
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcf03f3fc0cc03f3f0fcc0033c00ccf03ec03cbc0f2fc0fbc033
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 751903467
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fcfc0d03cbc3e00c400d0003c0033f0c0d
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 751911467
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330fcfc3e00f8c3e30ccc0df034cfc0003c0000c40f2
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 751935467
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2f0fbc3300c4c3d0003c0033f3c3d
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 751959467
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2f0fbc3300c4c3d0003c0033f3c3d
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 751975467
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330fccc3ef0f40f2f0fbcfc00c40fc0003c0033f0c3d
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 758247467
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0f83f300c400033f00f2
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 761463467
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334c00df003430cdfc3f000310000030fc3c3f30031
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f300fcc33f33cfccf03e003c8c0f2f03cbf03e
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 761471467
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ff133340310000cfc3ff0cf1
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fefffb0fe0fcb03ef0fbcfe
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 761503467
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303cbc3efcf830d0000cfc00c4ccd
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 761511467
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3fbffe0cf83f2f0fbf3e3f340f13334ffc0000cfc00c40f2
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 761543467
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfe03c8ffdfff7c3ef3f7c3d33f40310000cfcf0c43fd
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 761551467
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303cbc3e00c400033f0cfd
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 761575467
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00c433133f43fc00003c033f0ffc
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff8cfe03cbc3efcfbcfe
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 761583467
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f3f0f80f20fcbcfe0ff43f133f4ffc0000cfc00c4ffd
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 761591467
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f3f3f83f2f0f83fe3ff43f133f4ffc0000cfc00c40f2
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 764647467
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe33fbcfe3ff80f20fc8ffc0000cfc00c7c3e
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 8447847467
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c803103c8cfc00003000cf0ffc
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fffef0fbf3ef3f83f3
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 21247847467
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00c433103c83fc00003c033f0ffc
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1999847487
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce33cbcf203c8c31f0c70f200c4cfcf3f00fc0003000c3f3031
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cc0ff03f3cf003cff3ffcc3f3333bccecfcf00f
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 2015847487
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c430fc0f3f00031f03000cc000003c00000303ccc0
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f00fccf00f00c3c30ce3ccc400f2033c83cce
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 2031847487
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcfe03f8cfe0fccc31f0c4cfc000300000c40f2
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 2047847487
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c8c31f0c70f200c4cfcf3f00fc0003000c3f3031
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf303fc0fcf3f3f33fcfcfec3f8cfe0fcfff3
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 3267095487
noncomputable def c1582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cc0ff0003c0c00f000000c00f003f00
noncomputable def c1582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03400dc034c0dccc70f13ff0031c0c73f1
noncomputable def c1582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1582tll c1582tlr
noncomputable def c1582trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc80f233cbcf2c3343cd3c37f0d03373cd
noncomputable def c1582trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0fcfc0ff0ccf33fccff0f
noncomputable def c1582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1582trl c1582trr
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1582t⟩
theorem c1582tll_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tll.values = true := by
  decide +kernel
theorem c1582tlr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tlr.values = true := by
  decide +kernel
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1582tll c1582tlr (by decide +kernel) c1582tll_closed c1582tlr_closed
theorem c1582trl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582trl.values = true := by
  decide +kernel
theorem c1582trr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582trr.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1582trl c1582trr (by decide +kernel) c1582trl_closed c1582trr_closed
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 3267175487
noncomputable def c1583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3fc003f0cfcf3003c000000c03300fc0
noncomputable def c1583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcfc703d0cf733100c70310cc70f1
noncomputable def c1583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1583tll c1583tlr
noncomputable def c1583trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203c8cf2f3c83fdfcf40fdc3f73fd
noncomputable def c1583trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3cf0f0fccc0ff03ff0f
noncomputable def c1583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1583trl c1583trr
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1583t⟩
theorem c1583tll_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tll.values = true := by
  decide +kernel
theorem c1583tlr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tlr.values = true := by
  decide +kernel
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1583tll c1583tlr (by decide +kernel) c1583tll_closed c1583tlr_closed
theorem c1583trl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583trl.values = true := by
  decide +kernel
theorem c1583trr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583trr.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1583trl c1583trr (by decide +kernel) c1583trl_closed c1583trr_closed
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 3267191487
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd03c80fdc3f43fd00c70310000cfc3ff303d
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcfffc83f3f3c83f23fcbc0f
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 4547071487
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfc0f33cc0f2f0cfcf3f0340313037c3c0003c0033f3032
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 4547079487
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00c8f00dfc037000dc00c4000df0037f0fc0c3f330fcfc00000000c0033000fc0f00031
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00ffcfccf00ff0fcc03f3c0fccf3f33c3cfc033fc0cc0033c03cbc0f2c00cff0f3
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 2) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 2) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 2) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 4547095487
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cfc00c4c3c0003c0000f3c3c
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf30fcfc33c0c80f230cccf3
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 4547103487
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3cc3f3f0cf03203c8cf330340310037c3c0003c0033f3c0d
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 4547119487
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c4c0df037c3c0003c0030f0cfc
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fcc00f303ccf303cbc3303cfcf3
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 4547135487
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfc0f33cc0f2f0cfcf3f0f403130f7c3c0003c0033f3032
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 4547159487
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfc0f33cc0f2f0cfcf3f0f403130f7c3c0003c0033f3032
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 4547175487
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cfc00c40fc0003c00f0f0cfc
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f3303ccf3c0c80f2f0cfcf3
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 5827055487
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf200cf0f2c0340f233c8031c0c4cfc0000c00f3f000d
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c00ff03cff30fcf3f3ffcc0cf
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 5827095487
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33c03fc0330c03400f20c0cc30fc000c4f000000033000000f3c00d
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 5827175487
noncomputable def c1595tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333ccc0f3f03c3f3003cc0cf303fcc0fc30330c03c303f0000000330000c3000cc0
noncomputable def c1595tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dff3f33cfc3f3f00031f33f00cfc333f0f0fc0c3f330fcfc3f03cfc
noncomputable def c1595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c1595tll c1595tlr
noncomputable def c1595trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033033cbf33d003cbc033cccf7c33d0ccf4033d3c0f7f03d30cf4f33d
noncomputable def c1595trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf00ffc03f330fff3cfccf33f3cff0f3f03ccf0f3333cc03f3
noncomputable def c1595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1595trl c1595trr
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1595t⟩
theorem c1595tll_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595tll.values = true := by
  decide +kernel
theorem c1595tlr_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595tlr.values = true := by
  decide +kernel
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c1595tll c1595tlr (by decide +kernel) c1595tll_closed c1595tlr_closed
theorem c1595trl_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595trl.values = true := by
  decide +kernel
theorem c1595trr_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595trr.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1595trl c1595trr (by decide +kernel) c1595trl_closed c1595trr_closed
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 5827191487
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf200cf0f2c0f40f233c8031c0c4cfc0000c00f3f003d
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c00ff03cff30fcf3f3ffcc0cf
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 8387063487
noncomputable def c1597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfc03cc00003c000c03fc0
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037331c3c73f1fff003133f3cfc3ff3031
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1597tll c1597tlr
noncomputable def c1597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfff2f0cff3333cbcf23c37f0d03c8ff2
noncomputable def c1597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fc0f0fccff3ffcff0f
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1597t⟩
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tll.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tlr.values = true := by
  decide +kernel
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597trl.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597trr.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
