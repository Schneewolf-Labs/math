import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1038M : Machine 4 := unpackMachine4 1163437537
noncomputable def c1038tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x851000b767c18712b192800001915221c001dfb22a241c9800b767c0000a9106004c7c000160c00000000600181c00006002c1c0000600887c000160c
noncomputable def c1038tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x6ea152f5ae478dd7ad7ea06ea092f5ae4372892f5ae400392b18e9800385bb8e9894e41925e8c50e5faa5e8c94e5faa5e8c18dd7ad7ea0
noncomputable def c1038tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5558787792524) c1038tlll c1038tllr
noncomputable def c1038tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x30a0179092b1931079085bb9310006d7ad7f2838816a563041c996a5630441057ad4afc4d057ad4afc89057ad4afc85116a56304
noncomputable def c1038tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x68f1dc96f090a316bf54dd68f16bf54dd68f18c96f090001dc7363900016bf646d0a30003241d6858003241d00018c736390a318c96e71
noncomputable def c1038tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 142805505) c1038tlrl c1038tlrr
noncomputable def c1038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3790664063716) c1038tll c1038tlr
noncomputable def c1038trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1c980033e4a50d00002c2e94d00002c2e0a3191538460014a91180e00009191c1668580000e0200019090e020014000180e00015191c16
noncomputable def c1038trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x790819288be85116bf82aa68f092f84b668f152f84b650d17ad789694d17ad78961871fb2405600381924c660039faa4c661c996bf82aa
noncomputable def c1038trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9143985585738) c1038trll c1038trlr
noncomputable def c1038trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x6d2b1951e372952372d26ea000b68ee372800b68ee6ea092372d2372892372d26ea16a568c637296a568c638816bf82ca6ea152372d2
noncomputable def c1038trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x94d1faa46f350d0192465b94d0192465b50d1faa46f30001fb212030014192323318dd2b1512678dd2b1512678dc5bb51260015faa3233
noncomputable def c1038trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 29087208734) c1038trrl c1038trrr
noncomputable def c1038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8317735438526) c1038trl c1038trr
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 700079672834) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 7 0x16bf16edfb24ac552f24bd7ad7ea96a564541922a4400b000c000), (unpackWindows 18 2 7 0x372a1447909a3c78dc63794d14346ea0726388061c006da16003828c0014000), c1038t⟩
theorem c1038tlll_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlll.values = true := by
  decide +kernel
theorem c1038tllr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tllr.values = true := by
  decide +kernel
theorem c1038tll_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5558787792524) c1038tlll c1038tllr (by decide +kernel) c1038tlll_closed c1038tllr_closed
theorem c1038tlrl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlrl.values = true := by
  decide +kernel
theorem c1038tlrr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlrr.values = true := by
  decide +kernel
theorem c1038tlr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 142805505) c1038tlrl c1038tlrr (by decide +kernel) c1038tlrl_closed c1038tlrr_closed
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3790664063716) c1038tll c1038tlr (by decide +kernel) c1038tll_closed c1038tlr_closed
theorem c1038trll_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trll.values = true := by
  decide +kernel
theorem c1038trlr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trlr.values = true := by
  decide +kernel
theorem c1038trl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9143985585738) c1038trll c1038trlr (by decide +kernel) c1038trll_closed c1038trlr_closed
theorem c1038trrl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trrl.values = true := by
  decide +kernel
theorem c1038trrr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trrr.values = true := by
  decide +kernel
theorem c1038trr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 29087208734) c1038trrl c1038trrr (by decide +kernel) c1038trrl_closed c1038trrr_closed
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8317735438526) c1038trl c1038trr (by decide +kernel) c1038trl_closed c1038trr_closed
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 700079672834) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 1163437557
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc0cce00ccc300e003c80cf200c380ccd00334c0cd0ccf00030cc0c0303c003c4c032
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 1163437577
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3c33c0ff000c0c303cc0c3c
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf34032c0cb0cd03c70f103343cd
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1040tll c1040tlr
noncomputable def c1040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e003b00e30383f203cb0f233cb3f2
noncomputable def c1040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf38333cccccce3c380cec3383ce
noncomputable def c1040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1040trl c1040trr
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040trl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trl.values = true := by
  decide +kernel
theorem c1040trr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trr.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1040trl c1040trr (by decide +kernel) c1040trl_closed c1040trr_closed
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 3787437217
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30334cccd00c373ff0003c40f0dcf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0ccf003cc33330fccc03f30f038cf320c038cc3233f34c03230cc80c33
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 11467437217
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c03f303fcc0f330c0383333033ccc0323033403cd0f3c00030cc0c030f0003c40332
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 7691453397
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f303f4c0320c03b300c003c73030000c030300c03000fd
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 20491453397
noncomputable def c1044tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa044f2a15e780006a0579e044da815e7cd136a00001344c600aaa800040c00000000600aa38000180579e00006015ea800040c
noncomputable def c1044tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155344f3e00550113cf82ed4044f3e37b50113cf8579e89a3930008811346457aa044d0d15eacd13434579e0023930008cd13464
noncomputable def c1044tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1506057126964) c1044tlll c1044tllr
noncomputable def c1044tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17689e76a400022798950154000ea74002a279da9ded48e5f3e00000003281ded5344f3e00552397cf82ed48e5f3e00002263281
noncomputable def c1044tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36af000dabd2abc000eaf76af0003abd2abc0036af4bbdf2f9da9def689e76a4002f2f9da90177cbe76a77bdf2f9da9
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806818913705) c1044tlrl c1044tlrr
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804581883128) c1044tll c1044tlr
noncomputable def c1044trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2abd344de8b6af00007a22abc044de8b6af01137a2000a044d438002cd1350edabc89b6af40550000382000a0001438aaf00007a2
noncomputable def c1044trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xded53473d78bb5011cf5eded40473d78bb54d1cf5e015489a3d38bb52268f4e01540023d38bb50008f4eded40023d3b7b52268f4e
noncomputable def c1044trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757908768674) c1044trll c1044trlr
noncomputable def c1044trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdabc89a1fc8bbda397566def68e5d59b6af00087f22ef7344d59b7bdcd135662ef6044d59b7bd81135660177344d59805da397566
noncomputable def c1044trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36af22689d72abc002275f6af00089d72abc89a275c00022689c7dabc0472efcaaf4d1cbbfdabd3472efc05500089d7
noncomputable def c1044trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734172138431) c1044trrl c1044trrr
noncomputable def c1044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25099842918) c1044trl c1044trr
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734207072957) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9a3804711cbcd13022689a00040000), (unpackWindows 10 3 5 0x36af155edef65dec05def6a2ed402a80028000), c1044t⟩
theorem c1044tlll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlll.values = true := by
  decide +kernel
theorem c1044tllr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tllr.values = true := by
  decide +kernel
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1506057126964) c1044tlll c1044tllr (by decide +kernel) c1044tlll_closed c1044tllr_closed
theorem c1044tlrl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlrl.values = true := by
  decide +kernel
theorem c1044tlrr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlrr.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806818913705) c1044tlrl c1044tlrr (by decide +kernel) c1044tlrl_closed c1044tlrr_closed
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804581883128) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044trll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trll.values = true := by
  decide +kernel
theorem c1044trlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trlr.values = true := by
  decide +kernel
theorem c1044trl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757908768674) c1044trll c1044trlr (by decide +kernel) c1044trll_closed c1044trlr_closed
theorem c1044trrl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trrl.values = true := by
  decide +kernel
theorem c1044trrr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trrr.values = true := by
  decide +kernel
theorem c1044trr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734172138431) c1044trrl c1044trrr (by decide +kernel) c1044trrl_closed c1044trrr_closed
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25099842918) c1044trl c1044trr (by decide +kernel) c1044trl_closed c1044trr_closed
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734207072957) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 7691453597
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10ccf3333c003c43330000c3303000cc3303c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0cc38c0cf0333cccf2033f4c032303c8300e
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 20491453597
noncomputable def c1046tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040002623281001e04c5352eac0131ab0c33004c6ac0007c5314d4000a04c6aa0aa9800048cc32600012330c3800018000000000600aa38000180000114c4600aac0131ab0
noncomputable def c1046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa04c5438002c53150e66180000e08055000038256180000e08002800050e561898d6f855752635be165d498d6f85986000399d0154000e675586000399d015498d6f859862635be1
noncomputable def c1046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40064917) c1046tll c1046tlr
noncomputable def c1046trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x661800271180552629c4665d400271180550009c4655d400271195860009c46bab114c589b0cc01316262ab114c5898aac0131626bab0000189b0cc0000626bab004c589b0cc4531626
noncomputable def c1046trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158600098cf6618002633c00026298bfbaaf14c555b0cbc5315560154002633eeab8131556c32e04c55599862629c4665d498a71195862629c462aae04c5558aabc531556
noncomputable def c1046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474555976774) c1046trl c1046trr
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365667366) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4531026298a40048000), (unpackWindows 13 3 5 0x6198bab055630cbdd572aaecc3158632ea55d402a80028000), c1046t⟩
theorem c1046tll_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tll.values = true := by
  decide +kernel
theorem c1046tlr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tlr.values = true := by
  decide +kernel
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40064917) c1046tll c1046tlr (by decide +kernel) c1046tll_closed c1046tlr_closed
theorem c1046trl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046trl.values = true := by
  decide +kernel
theorem c1046trr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046trr.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474555976774) c1046trl c1046trr (by decide +kernel) c1046trl_closed c1046trr_closed
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365667366) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 6155477217
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03c033c0ccc0f333b00e30380323ff7ffdc0cbcce
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 20491477297
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f1c3c00cc00c0c3003c30cc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcccef33803fc0cb00e03f70fd00c8c0e
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 24459477217
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0cc3fc0c80fdc3f40f100c0c30c3c4c0e
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 24523477217
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec3f4032c0cb0f100c0c3003c40fd
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff3c3033b0ce0f0cfc3
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 24779477217
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc300e0cf0f303f03cf4c0fd000c33030003c4c032
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 25099477217
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0fcfffdf3f4ffdc0c80fdc3f40f100c0c30c3c4cfd
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3fcfff3f0fccff
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 25163477217
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec3f4032c0cb0f100c0c3003c40fd
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffccc3f03ff3f3333bcce0fccff3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 25419477217
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce003b00e3038032cff4ffdfff7032
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ff383f3cfcf3ce333bcce0f38fce
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fc0ffc3ffcff
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 11493217
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4310000de740540df19b1000037c565400000032810001158ca04054000379d621801be280002806f8a02a1801be281883800018000000000600a8380001800000f8ac602686006f8a0
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x622601bd11a689806f4462a1801bd1190c4000363e44d0000d8f8a89806f446000af8ad039886000040e9a1800010390c4000038244d037c66c40540000382000a00010380540df162e
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152139598257) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf100def8ac0018000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152139598257) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 11501217
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf338c0e333b032c3f4032c03bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 1291509297
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8c0ecfcb0320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 2571509297
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd03c7ccc00c7c3000c0c3033330f1
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec03f3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 3851509297
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2303b3f2c0c83f23fcb0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 7691509297
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7ccc03c7c3000c0c3033330f1
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b00f0f3b3ce3f38c0e033bff2cfc8ff2003b0ce
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 8971509297
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4032c3f70f103f4cfdf0c7ccc30c7c3000c0c3033300f1
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3b00fcf3b0ce0f38fce303bff2003b3f2f0c83f23fc80ce
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 10251509297
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32f3f70fd33f4032c3c7ccc03c7c3000c0c3033300fd
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec03f3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 14091509297
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc8c0ecfcb0320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 15371509297
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd03c7ccc30c7c3000c0c3033330f1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec0ff3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 16651509297
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7ccc03c7c3000c0c3033330f1
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec0ff3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 20491509297
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff03333cf000c0c3033c0ff0
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40fdff300f1c3c70fd
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bff2003b3f200cb0320fc8ff2
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfcec3383cecf3bfce
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 21771509297
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1f3c7ccc00c0c3033300f1
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ef038ff2c0c83f2cfcbff2
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 1291509497
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4cfc00c303030c3cfc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c0ef03b3f2c3f70320fc8ff2
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 2571509497
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd03c7cfcc0c7c3000c0c3033f30f1
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef03f3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 3851509497
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc8c0ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 8971509497
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f0f40fdc3f40f1c3c4cfc00c0c30f3f0c3d
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef03c0cec338cce003b00ecfc8ff2ffc8c0e
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 10251509497
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc0ef038ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 14091509497
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7cfc03c7c3000c0c3033f30f1
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f38c0e033bff2cfc8ff2003b0ce
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 15371509497
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd03c7cfcf0c7c3000c0c3033f30f1
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0ff3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 16651509497
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7cfc03c7c3000c0c3033f30f1
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0ff3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 20491509497
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fffc8c0ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 21771509497
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3f4cfdf3f40f1c3c4cfc00c0c30f3f00fd
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f38c0e033bff2cfc8ff2003b0ce
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 23051509497
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3038ccef33bff20fcb3f23fcb00e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 75517237
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3303b0fdc0c83c3c3c70cc03c400c00c0c3003300fd
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 75517277
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30038032c0c8c0e03f40f1c3c40cc00c0c30c3330fd
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 75517337
noncomputable def c1081tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ccfc33f30cccc03f30cc3c33c3000cc33030000c030300f0c03330
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccc33330c0cccfc3000cccc330c30cccc30cc0c30033300ccf030cf0c
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffd300c8ccfd303f40cfd30ff400f1033c4cfcc30f3333cccff3000fd
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0c3f0e0f038330e00f0cc3f233fc8c0f230cc8cf32333c8300e
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1081t⟩
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  decide +kernel
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 75517397
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3fc43f1cfc7ff103c40ccc3300f000c0c30c3c30f1
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c33c0ff03cf0fcce0c0cc0ec0cb00e333b303
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 75517477
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f70320f0c0f1c3c40fc00c0c30c3f00fd
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 75517537
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa60071cd8016c000e3314cb00038cc000a01c73600004731ca000000000600aa38000180628e00006000040e398bc
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x531438e6ac54c5000399d015438e6ac40000e39795aa9801c73600000003281000198e4a04055000399d
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693828193496) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa600715665314000d9195550003646015438e59198a6000050e01540000e094c50000382000a000143aaa6000050e
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa9801cecacaa60073b2b629801cecac000472f40362aa01c559aaaa8071566000b1cc55980028073b2b
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732963476838) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465940941489) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe398e6201c40018000), (unpackWindows 11 3 5 0x155558aa9555aa98c530aa62aaa531402a80028000), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693828193496) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732963476838) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465940941489) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 75517557
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103f43f1cfc4ff1c3f00f100c0c3003f30f1
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc33038cce00cb032c03bcce
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 75517577
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3c40fdc3f4cfcf3f00fc00c0c30c3f00f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3cf38fce0f0c0cec33800ecfc8ff230383ce
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 75517597
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f70320f0c0f1c3c40fc00c0c30c3f00fd
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 139517217
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f03230383c3c3c40fd00c0c3003c70fd
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 203517217
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3033800e303b0ce00c80fdc3f40f100c0c30c3c7032
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 2827517217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdc0c803d03f70fd00c40f100c0c30f0c30f1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c00f033f0cf0f0f3c330380c3c30cfc3
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 4107517217
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0c00e303b3c300c80fdc3f40f100c0c30c3c7032
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 10507517217
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3c40fdc3f4ff0ffc0cf000c0c30f3c00f1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33cc0e0f0f332c0c83323ccb3c3
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 15627517217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc0e0f0cfc3c3f4c3d03f40f100c0c30c3c7032
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 16907517217
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c330383c33f0c0fdc3f40f100c0c30c3c7032
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 20747517217
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812ab001bef426ac006fbd0c2b001bef400003eefba000000000600aa38000180c28e0000600002806fbd0
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56140000e095850df79e101540000e080550df79e1000037dda54055000389d5614000e2755350df79e1
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98529921) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac006f55e2aa601bd57a6a9806f55ec2a601bd5795850003c3e9ab0000143b0ac000050e54d4000f0f80550df7c3e
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5628000df1c0040df77b70168000df1e6ac0071a2b0000fbb500c0028071a2b2ab001c68af0ac0071a2b
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737080670) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf77dde01bc0018000), (unpackWindows 11 3 5 0x185626ac1558c2a7354caa9ab0a54d402a80028000), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98529921) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737080670) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 22027517217
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c8ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc3ff0c0fff3383c3c038c0e333b3c3
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 395517237
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3543aeaf200000eba71400003ae9cd15f80eba734928e0000603f04000018000000000600aa380001806a8e00006015f8000040c
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15f800036a10354000ea760d50003a9d5494000ea740000003281cabe000e1500070075ee8fc1c01d7ba00550003a9d
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2256215452616) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x354000e558002800050efc1a0001439aa9000050e01540000e0a0d50000382fc1b5d5f2a40000ebd6b957e03af5ae55250000382
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aa90075d2b000a01d74ac0068075d2bfc1a01d74ac006807557603723ae957a0dc8eba55e6e5401d7fabf068075576
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2256200022358) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1836416169) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d7401d40018000), (unpackWindows 14 3 5 0x32afc1b90372d5495f87e0d001adca952541aa035402a80028000), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2256215452616) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2256200022358) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1836416169) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
