import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c480M : Machine 4 := unpackMachine4 727147237
noncomputable def c480tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2387b394bc8019f4952f22387d254bc8019ece52f20067800040c00000000600cf40000180c3d00000602387800040c
noncomputable def c480tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1c0d97dbd019e000d8863878003621000c365f6f40007292a198e1e01b2fc0000000320100012a4a8640000d9ca19
noncomputable def c480tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783515120) c480tlll c480tllr
noncomputable def c480tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68f292a61c471ca5f6f4068ca92a618e232a4a9840037297dbd000d2a5f6f4d1c4a97dbdc4712a5f6f4d1c7297dbd
noncomputable def c480tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc4712a2a3b40034a8a8ed34712a2a3b4d1c0d8a8ed01a236729863888d9ca61000c362a3b711c0d8a8ed
noncomputable def c480tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441943263841) c480tlrl c480tlrr
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374784806333) c480tll c480tlr
noncomputable def c480trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2388d254c2a01a201b30aa388806cc2a01a349530a800052543023471ca2a3b711c728a8ed00000190c080003394302
noncomputable def c480trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1c33949463471495251b11c5254946000cce5251b11c006ce3e8e22ce530a8003006ce3e347001b38f80035254946
noncomputable def c480trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28105591850) c480trll c480trlr
noncomputable def c480trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x311c00037b38e36ce5157800300037933470000dece38dd25455e01b601b157a38d806c55e01b7495157806db39455e
noncomputable def c480trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc4703671f4c0030d9c7d334703671f4cd1c72927d334712a49f4f11c4a927d3000dca49f4f11c72927d3
noncomputable def c480trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883501011) c480trrl c480trrr
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374824638790) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 925411565) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1b38ce5292a7292952401b00018000), (unpackWindows 8 3 5 0xc47068e238880d18e1e033c0030000), c480t⟩
theorem c480tlll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlll.values = true := by
  decide +kernel
theorem c480tllr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tllr.values = true := by
  decide +kernel
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783515120) c480tlll c480tllr (by decide +kernel) c480tlll_closed c480tllr_closed
theorem c480tlrl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlrl.values = true := by
  decide +kernel
theorem c480tlrr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlrr.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441943263841) c480tlrl c480tlrr (by decide +kernel) c480tlrl_closed c480tlrr_closed
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374784806333) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trll.values = true := by
  decide +kernel
theorem c480trlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trlr.values = true := by
  decide +kernel
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28105591850) c480trll c480trlr (by decide +kernel) c480trll_closed c480trlr_closed
theorem c480trrl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trrl.values = true := by
  decide +kernel
theorem c480trrr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trrr.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883501011) c480trrl c480trrr (by decide +kernel) c480trrl_closed c480trrr_closed
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374824638790) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 925411565) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 727195237
noncomputable def c481tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a10000dea0068800040c8b220001031914000018000000000602284000018034500000601914000040c
noncomputable def c481tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb22000d0f2f2472997a88b22000d0f2f2465597a88a103565ea2f240d597a88a119565ea228472997a8
noncomputable def c481tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239479097256) c481tllll c481tlllr
noncomputable def c481tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a11ca71f42284655c7d0bc919571f422840d5c7d08b23ca710f2ec8f29c43cbc903571f422c8e55c43c8b2235710f2ec88d5c43c8b23ca650f2ec88d5943c8b2395650f2ec8e55943cbb23ca650f2ec8e55c43c
noncomputable def c481tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390297515068) c481tlll c481tllr
noncomputable def c481tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6450acab3c1914006acf001a201ab3c000be55996c05e54e5119000b8d5996c002fca665b01792b9446405e54ca91919142b9446405e4aca9191914006a46405e401a91919142b2a46464514ca91919145394464
noncomputable def c481tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6450acbd485914006f52105e401bd4862c880035216450000d4840688003521bb22000d484000729c20101a34e533c0000000320101a2ae533c1914532acf001a34cab3c19142b94cf064514e533c00000d5ca19
noncomputable def c481tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28096769264) c481tlrl c481tlrr
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239599261648) c481tll c481tlr
noncomputable def c481trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb223565484179538f5218b2235654841792b8f52164514cbd484179532f5216450ae3d485914538f521
noncomputable def c481trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb2395728c400b8d5ca318b2395728c62c88d5ca31bb2395654862c8f299521bb23ca65486ec88d5ca31
noncomputable def c481trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390389789985) c481trlll c481trllr
noncomputable def c481trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8b23c7a988a2c8e5ea622bb2397a988a2c88dea6228b2201a988aec8806a622bb2237a98880005384302000dca677140000064302000c35677162c8f29ca31bb23ca728c400bf29ca31000d95677140002b94302
noncomputable def c481trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3193293361) c481trll c481trlr
noncomputable def c481trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x14e5397800bf1ea64a0000ae5397800b8dea64a64594e539181765394e46002f97a99299162b94e4664594cab918176532ae466458acab918003006ae46645801ab918176006ae4605d8acab9181762b94e46
noncomputable def c481trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd957234c176538f8ab000c357234c1762b8f8ab05d94cbe2ad9162b8f8ab64594e3e2ac1762b2f8ab05d801be2ad9162b2f8ab6458000e2ac003729c8930000aceee6c000533bb9b645801be2ad916532f8ab
noncomputable def c481trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320851) c481trrl c481trrr
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215036687906) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101245449505) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x394e655c1ab9ca672ac8d59a728ae529c7ab8fa65eacbc037d32a565401a80018000), (unpackWindows 10 3 5 0xb82f2bb23164406882ec6458c8a00030000), c481t⟩
theorem c481tllll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tllll.values = true := by
  decide +kernel
theorem c481tlllr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlllr.values = true := by
  decide +kernel
theorem c481tlll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239479097256) c481tllll c481tlllr (by decide +kernel) c481tllll_closed c481tlllr_closed
theorem c481tllr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tllr.values = true := by
  decide +kernel
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390297515068) c481tlll c481tllr (by decide +kernel) c481tlll_closed c481tllr_closed
theorem c481tlrl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlrl.values = true := by
  decide +kernel
theorem c481tlrr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlrr.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28096769264) c481tlrl c481tlrr (by decide +kernel) c481tlrl_closed c481tlrr_closed
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239599261648) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trlll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trlll.values = true := by
  decide +kernel
theorem c481trllr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trllr.values = true := by
  decide +kernel
theorem c481trll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390389789985) c481trlll c481trllr (by decide +kernel) c481trlll_closed c481trllr_closed
theorem c481trlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trlr.values = true := by
  decide +kernel
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3193293361) c481trll c481trlr (by decide +kernel) c481trll_closed c481trlr_closed
theorem c481trrl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trrl.values = true := by
  decide +kernel
theorem c481trrr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trrr.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320851) c481trrl c481trrr (by decide +kernel) c481trrl_closed c481trrr_closed
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215036687906) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101245449505) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 730315237
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc033303ccc030203f340c0200c3830c10c03000c10cfc00030300c030f00ffc003cd
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 730395237
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300c3030ff00fc33f000330f03cc00f00cc0030c0c0c30ccc0cf0
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1f3043c1c307fcc0304cc1cf33ccc0f330cc3c300cc3330fcc
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300efc0800ecc0bc020c08f02c00b3fd000b0fdff040fd0ff4c02
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3cf33303cc3f3c0cff0e00cf30ef03830e3c38333
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 733451237
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f00fc0f30fcc00f0f0c033000c303030c3330
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0c08fc103370cd33043c13f300c1c3073c1
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f300cf0333c0830ecc38c33
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 733459237
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc0ff033c00f0c3c03f03cc0330ccc0c3000c3030f0c3f30
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc040c13f303cccf30001c330f0c033030cc030c0ccc30ccc
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3400233340cdc3343cd0c3400dc0373c133043c13f0730d
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f330cc333c3cf30e00ccf020c0b3020c3b033
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 733467237
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f00fc0f30fcc00f0f0c033000c303030c3330
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc080cdc334ccd0f073c103070c13304fc1
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccc3303cf0f3cc38033003b00e0c3b033
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 733491237
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f00fc0f30fcc00f0f0c033000c303030c3330
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0c08fc103370cd33043c13f300c1c3073c1
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f300cf0333c0830ecc38c33
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 733499237
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc030ff000303f0c3c0cf0cfc3f30ccc0f30f0c0030c0c0c300cc00f0
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c07301c004fcc0004c010f330cc3330f0c0c3330c03333cc
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02000b0020f370cd33373cdcc34fc10c343c1c304cc1cf040cd
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c3cc3f3ccccc330ccc0f300cc30ecc3800ecc08f02c03b033
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 733507237
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f00fc0f30fcc00f0f0c033000c303030c3330
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0c08fc103370cd33043c13f300c1c3073c1
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f300cf0333c0830ecc38c33
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 733515237
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0c0c030330c33fc0c3f00cfc03ff0333c0c0f00c3c03330000c0c0300fcc03cf0
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0cf300ccc0f0e030cc0f3300c0803cd03f343fc10c30433c103334030e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 733531237
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30cff00c030330c0fcc0c0f0000c0c0300ccc0c3f0
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf300c380f0e030cc0cfd0c30433c10ff040302
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 733571237
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0fcc00f0c3c0330ccc0c3000c3030f0c0f30
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff40fdc3f4cfd0f073c103070c13304fc1
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccc3303cf0f3cc38033cc08f020c3b033
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 733579237
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f00fc0f30fcc00f0f0c033000c303030c3330
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff40fdc3f4cfd0f073c103070c13304fc1
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccc3303cf0f3cc38033cc08f020c3b033
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 739915237
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc00f300c0803cd03f34033e003043ff00c03030f0000c0c0300cfc030c1
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 739995237
noncomputable def c495tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0c030c0ccf033330f0000c0c0300c3c3000c
noncomputable def c495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fdcc30403fdc0ff700c13cf33f3cc0030430c1
noncomputable def c495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c495tll c495tlr
noncomputable def c495trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c0cf8c33ef0cfbc30200c0b030230c08033e
noncomputable def c495trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c495trl c495trr
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c495t⟩
theorem c495tll_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tll.values = true := by
  decide +kernel
theorem c495tlr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tlr.values = true := by
  decide +kernel
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c495tll c495tlr (by decide +kernel) c495tll_closed c495tlr_closed
theorem c495trl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trl.values = true := by
  decide +kernel
theorem c495trr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trr.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c495trl c495trr (by decide +kernel) c495trl_closed c495trr_closed
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 743043237
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3020cf80c100c30303030cc1
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2026243237
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f03cf0f30cf8f02330b33e0c0b0c13304c0c00c30300307302
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 22506243237
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc20cf80f30304cc100c30303030302
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 23786243237
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc20cf80f30304cc100c30303030302
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 25066243237
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08cc1f307c0c00c303030300c1
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cff3ef30833e3cf80f3
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 749443237
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cf80f3f3040c13304c0c00c3030f030302
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 755995237
noncomputable def c502tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x34518000037a8000d10000040c645910000040c0000000d5da988b228000001808b2280000040c0000000000180645080000018001a2800000180932280000040c
noncomputable def c502tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x346f200d5d454bc9910000343c000d100d5d454002f200d5d454bc99100d5dab0000d100d5dab03459100d5dab06459100d5dab0345910000343c
noncomputable def c502tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3317329660229544) c502tlll c502tllr
noncomputable def c502tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x5e480006ac748de571abb596c95e571abb596c01a280006ac748b2371abb596c932371abb596cbcaf200d5d454000171abb596c01a371abb596c05e571abb596c
noncomputable def c502tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x61abb5dc5000d100003521345910000352164591000035218b2280000352195e480006ac740000000003201000001abb52019322800003521
noncomputable def c502tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2496200633134196) c502tlrl c502tlrr
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1766855070307412) c502tll c502tlr
noncomputable def c502trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6430205e480006f5618de480006f56195e480006f5618de4c1abb5dc595e4c1abb5dc58b22c1abb5dc59322c1abb5dc505e4c1abb5dc501a280006f561
noncomputable def c502trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x60006aec6346f200dea622646f200dea622bcaf200dea622000d100dea622345910006a622645910006a622bc9910006a622002f200dea622
noncomputable def c502trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1466581762) c502trll c502trlr
noncomputable def c502trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x5e4c0006f8ab8b22c000038ab9322c000038ab01a2c0006f8ab000061abb58938b22c0006aec69322c0006aec6000060000389300000576bbb9b
noncomputable def c502trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbcaf2576bbbb3002f2576bbbb3346f2576bbbb3646f2576bbbb364591576bbbb395e4c0006f8ab000d1576bbbb334591576bbbb3bc991576bbbb3
noncomputable def c502trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2496217813022891) c502trrl c502trrr
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28776281321158) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28776729370053) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0xd5d1abb50006f0006a0000300000), (unpackWindows 29 4 5 0x95e578de5705e57932378b23701a3700017bcaf2646f2346f2002f2bc9916459134591000d195e4c8de4c05e4c9322c8b22c01a2c95e488de4805e48932288b22801a280000600000), c502t⟩
theorem c502tlll_closed : every (GhostNGram.checkLocal c502M c502S 3) c502tlll.values = true := by
  decide +kernel
theorem c502tllr_closed : every (GhostNGram.checkLocal c502M c502S 3) c502tllr.values = true := by
  decide +kernel
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 3) c502tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3317329660229544) c502tlll c502tllr (by decide +kernel) c502tlll_closed c502tllr_closed
theorem c502tlrl_closed : every (GhostNGram.checkLocal c502M c502S 3) c502tlrl.values = true := by
  decide +kernel
theorem c502tlrr_closed : every (GhostNGram.checkLocal c502M c502S 3) c502tlrr.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 3) c502tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2496200633134196) c502tlrl c502tlrr (by decide +kernel) c502tlrl_closed c502tlrr_closed
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 3) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1766855070307412) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trll_closed : every (GhostNGram.checkLocal c502M c502S 3) c502trll.values = true := by
  decide +kernel
theorem c502trlr_closed : every (GhostNGram.checkLocal c502M c502S 3) c502trlr.values = true := by
  decide +kernel
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 3) c502trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1466581762) c502trll c502trlr (by decide +kernel) c502trll_closed c502trlr_closed
theorem c502trrl_closed : every (GhostNGram.checkLocal c502M c502S 3) c502trrl.values = true := by
  decide +kernel
theorem c502trrr_closed : every (GhostNGram.checkLocal c502M c502S 3) c502trrr.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 3) c502trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2496217813022891) c502trrl c502trrr (by decide +kernel) c502trrl_closed c502trrr_closed
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 3) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28776281321158) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 3) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28776729370053) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 759043237
noncomputable def c503tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30f00fc333000c30300cc00f0
noncomputable def c503tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33330cc030c0c0c30f0c
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c503tll c503tlr
noncomputable def c503trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cf30fcc0304cc1
noncomputable def c503trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf33ecc08f020cf80f3
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tll.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tlr.values = true := by
  decide +kernel
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503trl.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503trr.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 2042243237
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0303f0cfc000cccc00f000c30300cc30f0
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cccf30fcc03330cc0c3330c3c30ccc
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308f02030b0c23f0430233043c1cf07302
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3c3f3ccf80f3c3cf3f3
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 3322243237
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0cc200cf800f30030430c1000c0c0300c0300302
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 5882243237
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0cc200cf800f30030430c1000c0c0300c0300302
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 8442243237
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c0cc30cff0333c0c3f00c030c33033cc00c30000c0c030330c0c0f0
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c00f300cf80f3e033cc3fc100c083cc10030430c10cf040cc2
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 16122243237
noncomputable def c508tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c508tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103073cc3f30c01c330ccccc30f0c03303cc
noncomputable def c508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c508tll c508tlr
noncomputable def c508trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc200f8f02030b0c23f0430233043c1cf07302
noncomputable def c508trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33fc3cc3f30cfb33e03cf3f3
noncomputable def c508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c508trl c508trr
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508tll_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tll.values = true := by
  decide +kernel
theorem c508tlr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tlr.values = true := by
  decide +kernel
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c508tll c508tlr (by decide +kernel) c508tll_closed c508tlr_closed
theorem c508trl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508trl.values = true := by
  decide +kernel
theorem c508trr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508trr.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c508trl c508trr (by decide +kernel) c508trl_closed c508trr_closed
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 18682243237
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc01aa6d80e8806a9b600000190c09d1680035218c5a000d4840000d5371a0000000c805d16800040c8c5a00010322d4000018000000000600cd40000180019a00010300668003521
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d3ad6b180e8ceb5ac67462a9d6b180072a75ac603a2a9d6b1a318aa75ac67462354eb180070d53ac603a2354eb180004eb573a8c6201aa6d80002a7573a00015ad5cea3188d53ac6
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999441930678) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c6201aa33c0070d538d703a201aa33e31880036ab001c01aa33dd18806a8cf03a2000daae318d6b5ac6000c000da4c0e8d6b5ac68c633ad6b1800756b5ac674635ad6b19d1880036ab
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74635ad635e318d6b58d7001d5ad635dd18ceb58d78c633ad635c0e8d6b58d7001d3ad635dd18aa758d78c62a9d635c0072a758d77462354e35e3188d538d703a2a9d635c0e8ceb58d7
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62425217239) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999524027078) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15ad675aaa751aa601a80018000), (unpackWindows 9 3 5 0x463174620744007462d745a03340030000), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999441930678) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62425217239) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999524027078) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 22522243237
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0303f0cfc000cccc00f000c30300cc30f0
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cccf30fcc03330cc0c3330c3c30ccc
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c510tll c510tlr
noncomputable def c510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308f02030b0c23f0430233043c1cf07302
noncomputable def c510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc3f3ccf80f3c3cf3f3
noncomputable def c510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c510trl c510trr
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510trl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trl.values = true := by
  decide +kernel
theorem c510trr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trr.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c510trl c510trr (by decide +kernel) c510trl_closed c510trr_closed
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 23802243237
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0303f0cfc000cccc00f000c30300cc30f0
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cccf30fcc03330cc0c3330c3c30ccc
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308f02030b0c23f0430233043c1cf07302
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc3f3ccf80f3c3cf3f3
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 25082243237
noncomputable def c512tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c512tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333f0c033330c3033c0c0c30f0c
noncomputable def c512tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c512tlll c512tllr
noncomputable def c512tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c304fccf3303cccf33fcc
noncomputable def c512tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0b3023c0bfc10f073c13f04302
noncomputable def c512tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c512tlrl c512tlrr
noncomputable def c512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c512tll c512tlr
noncomputable def c512trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8fc2ff083c2c308cc2f30b3c2
noncomputable def c512trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0fe3cfbf3e03f8cfe
noncomputable def c512trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c512trll c512trlr
noncomputable def c512trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcccf3fff80f3c3cfcf3
noncomputable def c512trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c512trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c512trrl c512trrr
noncomputable def c512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c512trl c512trr
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tlll_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tlll.values = true := by
  decide +kernel
theorem c512tllr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tllr.values = true := by
  decide +kernel
theorem c512tll_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c512tlll c512tllr (by decide +kernel) c512tlll_closed c512tllr_closed
theorem c512tlrl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tlrl.values = true := by
  decide +kernel
theorem c512tlrr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tlrr.values = true := by
  decide +kernel
theorem c512tlr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c512tlrl c512tlrr (by decide +kernel) c512tlrl_closed c512tlrr_closed
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c512tll c512tlr (by decide +kernel) c512tll_closed c512tlr_closed
theorem c512trll_closed : every (GhostNGram.checkLocal c512M c512S 1) c512trll.values = true := by
  decide +kernel
theorem c512trlr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512trlr.values = true := by
  decide +kernel
theorem c512trl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c512trll c512trlr (by decide +kernel) c512trll_closed c512trlr_closed
theorem c512trrl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512trrl.values = true := by
  decide +kernel
theorem c512trrr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512trrr.values = true := by
  decide +kernel
theorem c512trr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c512trrl c512trrr (by decide +kernel) c512trrl_closed c512trrr_closed
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c512trl c512trr (by decide +kernel) c512trl_closed c512trr_closed
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 765443237
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30300c0cc30c3f0000c0c030303c0cff0
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0f3e003cc03020c30433c10ff04033e
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 704651257
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cd303000100c0c300033001
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf302c008c020c08f02
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 707867257
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302003b0cdc3040cdc00403030c0c0c0304c02
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 711067257
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c103370cd000700100c0c3030300c1
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc0800e
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 714267257
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc33700100c0c3030300c1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00e0c0b3023c08033
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 717467257
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3030300c1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00e0c0b3023c08033
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 723867257
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcdc304cc1cc04f0cc0040c133c33303cc0c3000c30300cc0c0c
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0cf30e033b333003b3023c08c020f373cd0c0830e
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 727067257
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c103370cd000700100c0c3030300c1
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc0800e
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 730267257
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc33700100c0c3030300c1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc0800e
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 733467257
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3030300c1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00e0c0b3023c08033
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 739867257
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30200fb0cdc3040cdc00403030c0c0c0304c02
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 743067257
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033700100c0c303030c01
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c0b03e
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 746267257
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30200fb0cdc3040cdc00403030c0c0c0304c02
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 749467257
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd303300100c0c30f0c00c1
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0ccc3303cc03e0c0b3023c0b03e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 759067257
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30200fb0cdc3040cdc00403030c0c0c0304c02
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 765467257
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30200fb0cdc3040cdc00403030c0c0c0304c02
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 1984675257
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f3c3ccf020c0b302c0cf0cdc3040cdc00403030c0c0c0304c02
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 4544675257
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc33700100c0c3030300c1
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f3c3cc0330c0b3023c0b033
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 9664675257
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c103370cd000700100c0c3030300c1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cc0f3c3ccf023008302cc08033
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 17344675257
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3c3ccf020c0b302c0cf0cdc3040cdc00403030c0c0c0304c02
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 22464675257
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3c3ccf020c0b302c0cf0cdc3040cdc00403030c0c0c0304c02
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 704691257
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c103304c0010cc33330c0030733300c0300330000c330300ccc3300c
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3ccc08c033303cf300200c08cccd303340ccd0c0083302
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 714299257
noncomputable def c535tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c535tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330dc3073c1c034f013004301cc040c1
noncomputable def c535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c535tll c535tlr
noncomputable def c535trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023008302cc08002c3343cdcf37002
noncomputable def c535trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcc333c038033c0cf333
noncomputable def c535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c535trl c535trr
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c535t⟩
theorem c535tll_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tll.values = true := by
  decide +kernel
theorem c535tlr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tlr.values = true := by
  decide +kernel
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c535tll c535tlr (by decide +kernel) c535tll_closed c535tlr_closed
theorem c535trl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535trl.values = true := by
  decide +kernel
theorem c535trr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535trr.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c535trl c535trr (by decide +kernel) c535trl_closed c535trr_closed
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 733499257
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30ff03030f0c3cc3f3000c0c30f0c0cf0
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc370c1cf0700dcc04f01c004c010c040c1
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b00230083020f373cd03370cd3334002
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f330cc333c038033c0cf333
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
