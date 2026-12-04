import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c694M : Machine 4 := unpackMachine4 163421297
noncomputable def c694tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56e801e270005a00789c06be801e2700b768000180000000006010530000180015a0000600b76800050c
noncomputable def c694tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56e909e270005a42789c06be909e2701afa0e789c06be908627015ba42189c0016839e27015ba0e789c0
noncomputable def c694tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24228497856) c694tllll c694tlllr
noncomputable def c694tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2dda39ce781f76c2139e0dddb084e78377680739e02dda01ce781f7680739e02ddb084e781f76e2109e00168000e780b76e2109e07dda000e781afa4e789c056e939e2700b7680039e0ddda000e783776e2109e0
noncomputable def c694tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24241473984) c694tlll c694tllr
noncomputable def c694tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a900000a05f76ce739e0dddb39ce783776c2739e0ddda39ce780b76c2739e07ddb09ce780b76ce739e0
noncomputable def c694tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a913c42055aa4431081500013c42055aa40f1081500018840a040000f1028100003c420540004310815
noncomputable def c694tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c694tlrll c694tlrlr
noncomputable def c694tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x56ef084f0d505bc213c356bef084f0d55bb8073c35416e01cf0d5afb8073c35016f084f0d505be210c35416e000f0d405be210c35000a000f0d54828003b99bb558843684b76e2107a9016e000f0d405b8073c35
noncomputable def c694tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 493589) c694tlrl c694tlrr
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162128533984) c694tll c694tlr
noncomputable def c694trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f39cf0d5afbc273c3556ef09cf0d405bc273c35416e39cf0d5afb8e73c3556ee39cf0d505bc273c35
noncomputable def c694trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb0c4ef46ed78f13bd16ab63c4ef440028073bd16bef39cf0d55bbce73c352ddb3c420f40028f13bd1
noncomputable def c694trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1124155735093) c694trlll c694trllr
noncomputable def c694trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6ab709e2175482c27885dbb5f09e2175aad8e7885d520a39e2176ed78e7885d000b09e2175482c21885d520a01e2174002c21885d6ab73c4ef45aadc313bd1000b3c4ef46ed7cf13bd1000a01e21740028e7885d
noncomputable def c694trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219014106065) c694trll c694trlr
noncomputable def c694trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3c42908002800068e416e0001a3aed54f1086d520b39e2176ed7ce7885d6ab739e21754828000302
noncomputable def c694trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa01e290aed7cf10a426ab73c42909aadc310a426ab63c42908002c310a42bb5f0c42908002cf10a42
noncomputable def c694trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218959567426) c694trrll c694trrlr
noncomputable def c694trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb54000100dafbce786ce56ef39e1b395bbc2786ce016f09e1b39afbc2786ce016f39e1b39afb8e786ce56ef0861b3805b8e786ce016f0861b3805b80786ce6bee01e1b395bb80786ce6bef0861b395bb8e786ce
noncomputable def c694trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561858254) c694trrl c694trrr
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753371229) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24576998453) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf109e073c421800f139ce1398e73842601ce78843101e2188400018000), (unpackWindows 12 3 5 0x6ab6adddafba0b7016f76bcb76ddaa6a90a4140028000), c694t⟩
theorem c694tllll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tllll.values = true := by
  decide +kernel
theorem c694tlllr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlllr.values = true := by
  decide +kernel
theorem c694tlll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24228497856) c694tllll c694tlllr (by decide +kernel) c694tllll_closed c694tlllr_closed
theorem c694tllr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tllr.values = true := by
  decide +kernel
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24241473984) c694tlll c694tllr (by decide +kernel) c694tlll_closed c694tllr_closed
theorem c694tlrll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlrll.values = true := by
  decide +kernel
theorem c694tlrlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlrlr.values = true := by
  decide +kernel
theorem c694tlrl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c694tlrll c694tlrlr (by decide +kernel) c694tlrll_closed c694tlrlr_closed
theorem c694tlrr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlrr.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 493589) c694tlrl c694tlrr (by decide +kernel) c694tlrl_closed c694tlrr_closed
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162128533984) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trlll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trlll.values = true := by
  decide +kernel
theorem c694trllr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trllr.values = true := by
  decide +kernel
theorem c694trll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1124155735093) c694trlll c694trllr (by decide +kernel) c694trlll_closed c694trllr_closed
theorem c694trlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trlr.values = true := by
  decide +kernel
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219014106065) c694trll c694trlr (by decide +kernel) c694trll_closed c694trlr_closed
theorem c694trrll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trrll.values = true := by
  decide +kernel
theorem c694trrlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trrlr.values = true := by
  decide +kernel
theorem c694trrl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218959567426) c694trrll c694trrlr (by decide +kernel) c694trrll_closed c694trrlr_closed
theorem c694trrr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trrr.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561858254) c694trrl c694trrr (by decide +kernel) c694trrl_closed c694trrr_closed
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753371229) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24576998453) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 227421297
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc733f1003c4fc31ff0c700f1c30c7f00c030c4c0f0000c0f030f03c3cc31
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fbc0030c0fb3302fcc08f0fec000830cdcc337030dfcfc4030df0c343302
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 291421297
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f10cfc733f1003c4fc31ff0c700f1c30c7f00c030c4c0f0000c0f030f03c3cc31
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000fc003fc3f8303e3c3f80003ccc0b30cd0cc0bc30d00c37030d0c337f302
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 419421297
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5580cd8d80164d8da2e005946368b80164000e360b5580066a00000000060005580001802d56000103005919b68b8
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28003b2d0000db39c5400046ce715000001d9c5400059ce2812d56d8c6360b55c6318d80000000ca040000ece281
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778892417240) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c636755000b1b46b2400299b6755000ad8d9d540028071ac9016a66c6cb405ab631b2d016b18c6cb4002b6d1ac9
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad00000c0c05ab6365c6016b18d971805a80035c6000adb3a4e8002c6ce93a000a01da4e805a99b65c6
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294251309) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46366c6c66d803b46316c6266c636736ce019a00180018000), (unpackWindows 4 3 5 0x16a5aac0028000), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778892417240) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294251309) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 483421297
noncomputable def c698tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d57673a360b5580718d82d56000e3600593a368b8016518da2e005900038d80164e75a2e0b55800040c016401da2e1b5580001800000000060005580001805b7000006000590e368b8
noncomputable def c698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16b673acb405a8071b2d000a000ecb400000767152d560019a856da8003b2d0000eb39c5400059ce28100003b38a04b55c6318d82d5638c6360b55ba318d80000000ca0400046ce715
noncomputable def c698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778926102744) c698tll c698tlr
noncomputable def c698trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb18d9d56ab68003ae1000a38d9d56ab68076755000ae759d54002ba36755000aeb46b240028071ac9000a3b46b2405ac631b2d016a38c6cb405aba31b2d2d563b39cd4002c6d1ac9
noncomputable def c698trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ac6365c6aad00000c0c05a8e365c6016a01d971805ab9d65c6016ae8d9718002c6ce93a000a01da4e80028ece93a5b6a000163aab68000c1a000aeb3a4e805a80035c6
noncomputable def c698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c698trl c698trr
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24354036525) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x8c6ce8d871b39d600ed18c5d188e3173a201c63673ace1d9d67380018000), (unpackWindows 6 3 5 0x16da80b5aada5aac0028000), c698t⟩
theorem c698tll_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tll.values = true := by
  decide +kernel
theorem c698tlr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tlr.values = true := by
  decide +kernel
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778926102744) c698tll c698tlr (by decide +kernel) c698tll_closed c698tlr_closed
theorem c698trl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trl.values = true := by
  decide +kernel
theorem c698trr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trr.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c698trl c698trr (by decide +kernel) c698trl_closed c698trr_closed
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24354036525) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 547421297
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d563b3a360b55bace8d82d56000e3600593a368b8016518da2e005900038d80165675a2e2ab60000c98016401da2e175580001800000000060005580001802d5600010300590e368b8
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaaea000ecb405a8eceb2d000001d9c540003ace71500011b39c540028003b2d00016738a04b55c6318d80000000ca04b558e318d82d5601c6360b55d9d18d82d56e8c63600000ece281
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778939721944) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xae8d9d54002c636755000b6759d54002c6d1ac92d5601d9d540028e36755000a3b46b24b558019ab1000a01c6b2405aba31b2d016b6746cb405a8e31b2d016b18c6cb4002bad1ac9
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2aba80005e6aad00000c0c05aba365c6016b675971805a8e365c6016b18d9718002807693a016a000d718002bace93a2d5600198880028ece93a000b1b3a4e805a80765c6
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293874477) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x118d9d1b0e36b3ac01da318ba311c636744038c6ce759c3b380018000), (unpackWindows 5 3 5 0x5575016a5aac0028000), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778939721944) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293874477) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 739421297
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc31f30c40c31f0033f00cc30c4c0f0f03c33030000c030303c0c0c00c
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4f3310ccc73331fccc7033130cc7fc31cf0c4fc3100cc7c331
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c700tll c700tlr
noncomputable def c700trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc334c0cd0033700cdf0337030d30c37f3f1ccfc4f3f100c37c30d
noncomputable def c700trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00cfc0330c0f8f0fefc3fb30c23c30bf302ccc08f3020c30bf0c2
noncomputable def c700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c700trl c700trr
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700trl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trl.values = true := by
  decide +kernel
theorem c700trr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trr.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c700trl c700trr (by decide +kernel) c700trl_closed c700trr_closed
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 803421297
noncomputable def c701tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ddb086270005a42189c06be93c42701f7680789c0016801e2700b76800050c6be83c4270005680001800000000060125300001802dda0000601afa43109c0
noncomputable def c701tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dda01ce780b76c2139e02dda000e78005a00039e02ddb884278005a4e789c07ddb89e270005a42789c0016839e2701f76c2789c07ddb39e270005a62789c0
noncomputable def c701tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162128554432) c701tlll c701tllr
noncomputable def c701tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c42055aa48f108150000000ca04000621028100003c40a04b76c3139e02ddb3c4e780b76e2739e02ddb09ce780b76ce739e02dda3c4e781aa48000281
noncomputable def c701tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16f88430d525be210c35000a000f0d405b8003c35496e000f0d54928003b99bb558843495aa4cf108156a930c420540004f10815000001e2054b76c21a7a9
noncomputable def c701tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70322197) c701tlrl c701tlrr
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787738999264) c701tll c701tlr
noncomputable def c701trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x496f89cf0d5afb8f13c35016f39cf0d525bce73c35016f89cf0d525b8e73c35016f09cf0d525bc213c35496e01cf0d405bc213c35016e39cf0d525bc273c35
noncomputable def c701trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x524b08621740028e7885d000a01e2175492807885d000b08621740028f13bd1000b0c4ef440028073bd16bef3c4f0d4b76cf1083dbb5f884ef44002cf13bd1
noncomputable def c701trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1854288247861) c701trll c701trlr
noncomputable def c701trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb3c429080028078a42496e0001a380028f10a42000b0c4290aed7e27885d524a0000c08002ce7885d000b09e2175492c27885d524b39e2174002800068e
noncomputable def c701trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ed7e210a6abb54000120c05bc2786ce016f39e1b3805be2786ce016e01e1b3805bc2186ce6bee3c41b39afbc3106ce6bef3c41b3805b8e786ce
noncomputable def c701trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561858254) c701trrl c701trrr
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1413730502749) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562318389) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x62789cf109e073c421800f13c4e1898f13c4e739ce1398e73842601ce78843101e2188400018000), (unpackWindows 10 3 5 0x1afba4b7016f76bcb76ddaa6a92a4940028000), c701t⟩
theorem c701tlll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlll.values = true := by
  decide +kernel
theorem c701tllr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tllr.values = true := by
  decide +kernel
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162128554432) c701tlll c701tllr (by decide +kernel) c701tlll_closed c701tllr_closed
theorem c701tlrl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlrl.values = true := by
  decide +kernel
theorem c701tlrr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlrr.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70322197) c701tlrl c701tlrr (by decide +kernel) c701tlrl_closed c701tlrr_closed
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787738999264) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trll.values = true := by
  decide +kernel
theorem c701trlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trlr.values = true := by
  decide +kernel
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1854288247861) c701trll c701trlr (by decide +kernel) c701trll_closed c701trlr_closed
theorem c701trrl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trrl.values = true := by
  decide +kernel
theorem c701trrr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trrr.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561858254) c701trrl c701trrr (by decide +kernel) c701trrl_closed c701trrr_closed
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1413730502749) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562318389) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 867421297
noncomputable def c702tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a0e789c06be839e2701afa00789c001690862701afa42189c04dda0000600b76800050c000000006014930000180015a000060005a00789c0
noncomputable def c702tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7dda01ce780b76e2109e07ddb8842780b7680739e02dda000e781f7680039e06be909e270005a4e789c06be939e270005a00039e0
noncomputable def c702tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24228891072) c702tlll c702tllr
noncomputable def c702tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1028100010c42055f76ce739e00000000ca0400062102812ddb09ce781f76c2739e07ddb084e780b768e739e07dda39ce780b76ce739e0
noncomputable def c702tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16f084f0d405be210c35016e01cf0d5afb8073c352ddb8869ea40028003c35000001e2055aa48003b99bb543c4349549b8003c35
noncomputable def c702tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82905109) c702tlrl c702tlrr
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787793132000) c702tll c702tlr
noncomputable def c702trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ed78f13bd1000b0c4ef44b76cf1083d000a01cef440028f13bd16bef09cf0d405bce73c35016e39cf0d5afb8e73c35016f09cf0d5afbce73c35
noncomputable def c702trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb5f39e2174002c27885dbb5f09e2174002ce7885d000b08621740028e7885d000b3c4ef46ed7cf13bd16a9201e2176ed78e7885d
noncomputable def c702trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219014106065) c702trll c702trlr
noncomputable def c702trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16f0861b3805b80036ce016e01e1b39afb80786ce000b0c42908002cf10a42000a0001a3949b800068e000a3c429080028078a42
noncomputable def c702trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb54000120eed78f10a6abb5f0c429aaed7cf10a6a6bef09e1b3805bce786ce016e39e1b39afb8e786ce016f09e1b39afbce786ce
noncomputable def c702trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1854287218382) c702trrl c702trrr
noncomputable def c702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1830864028418) c702trl c702trr
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1854287199285) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf109e073c421800f139ce1398e73842601ce78843101e2188400018000), (unpackWindows 9 3 5 0x35f7526e02deed796edbb54d5240028000), c702t⟩
theorem c702tlll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlll.values = true := by
  decide +kernel
theorem c702tllr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tllr.values = true := by
  decide +kernel
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24228891072) c702tlll c702tllr (by decide +kernel) c702tlll_closed c702tllr_closed
theorem c702tlrl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlrl.values = true := by
  decide +kernel
theorem c702tlrr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlrr.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82905109) c702tlrl c702tlrr (by decide +kernel) c702tlrl_closed c702tlrr_closed
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787793132000) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702trll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trll.values = true := by
  decide +kernel
theorem c702trlr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trlr.values = true := by
  decide +kernel
theorem c702trl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219014106065) c702trll c702trlr (by decide +kernel) c702trll_closed c702trlr_closed
theorem c702trrl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trrl.values = true := by
  decide +kernel
theorem c702trrr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trrr.values = true := by
  decide +kernel
theorem c702trr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1854287218382) c702trrl c702trrr (by decide +kernel) c702trrl_closed c702trrr_closed
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1830864028418) c702trl c702trr (by decide +kernel) c702trl_closed c702trr_closed
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1854287199285) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 931421297
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f1fcfc433f1ff0c400f1ccfc7f00c030c4c0f0000c0f030f03c0fc31
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff033fc3fbc033cc0cff3020c0fb30cdf0c3430cd0cc08f0fe
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 1059421297
noncomputable def c704tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5580ed8d80164d8da2e005946368b80164000e360b5580076a00000000060005580001802d5600010300591db68b8
noncomputable def c704tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28003b2d0000db39c5400046ce715000001d9c5400059ce2812d56d8c6360b55c6318d80000000ca040000ece281
noncomputable def c704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778896611544) c704tll c704tlr
noncomputable def c704trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c636755000b1b46b240029db6755000ad8d9d540028071ac9016a76c6cb405ab631b2d016b18c6cb4002b6d1ac9
noncomputable def c704trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad00000e0c05ab6365c6016b18d971805a80035c6000adb3a4e8002c6ce93a000a01da4e805a9db65c6
noncomputable def c704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c704trl c704trr
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294382381) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46366c6c76d803b46316c6276c636736ce01da001c0018000), (unpackWindows 4 3 5 0x16a5aac0028000), c704t⟩
theorem c704tll_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tll.values = true := by
  decide +kernel
theorem c704tlr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tlr.values = true := by
  decide +kernel
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778896611544) c704tll c704tlr (by decide +kernel) c704tll_closed c704tlr_closed
theorem c704trl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trl.values = true := by
  decide +kernel
theorem c704trr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trr.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c704trl c704trr (by decide +kernel) c704trl_closed c704trr_closed
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294382381) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 1123421297
noncomputable def c705tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d56eb3a360b55c6ce8d80164000e36005946368b82d56000e360b558ece8d8016438da2e005900768b80165675a2e16dc80001800000000060005580001802d5600010300593a368b8
noncomputable def c705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28003b2d016a3b3acb400000767150000eb39c5400046ce7152d56001da84000000328100016738a04b55ba318d82d576746360b558e318d82d5718c63600000ece281
noncomputable def c705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778865940696) c705tll c705tlr
noncomputable def c705trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ba36755000b18d9d54002d9d6755000aeb46b24002c6d1ac9000a38d9d54b558076735000a01c6b2405aba31b2d016b6746cb405a8e31b2d016b18c6cb40028ed1ac9
noncomputable def c705trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ac6365c6aad00000e0c05a8e365c6016a01d971805ad9d65c6016ae8d9718002c6ce93a000a01da4e80028ece93a000a000163aab68000c9e000aeb3a4e805a80035c6
noncomputable def c705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935207508837) c705trl c705trr
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293874477) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x118d9d1b0e36b3ac01da318ba311c636744038c6ce759c3b380018000), (unpackWindows 5 3 5 0xb5aada5aac0028000), c705t⟩
theorem c705tll_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tll.values = true := by
  decide +kernel
theorem c705tlr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tlr.values = true := by
  decide +kernel
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778865940696) c705tll c705tlr (by decide +kernel) c705tll_closed c705tlr_closed
theorem c705trl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trl.values = true := by
  decide +kernel
theorem c705trr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trr.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935207508837) c705trl c705trr (by decide +kernel) c705trl_closed c705trr_closed
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293874477) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1187421297
noncomputable def c706tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc31c0033c00cfc033c0f0000c0f030303c0000c
noncomputable def c706tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc400f1f30c4fc31ff0c700f1
noncomputable def c706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c706tll c706tlr
noncomputable def c706trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c2ccc0bf3020030b30cdc0c37c30d0c3343302
noncomputable def c706trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cc0033c00ccf0fe3c30bf0c20c0fbf0fe
noncomputable def c706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c706trl c706trr
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c706t⟩
theorem c706tll_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tll.values = true := by
  decide +kernel
theorem c706tlr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tlr.values = true := by
  decide +kernel
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c706tll c706tlr (by decide +kernel) c706tll_closed c706tlr_closed
theorem c706trl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trl.values = true := by
  decide +kernel
theorem c706trr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trr.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c706trl c706trr (by decide +kernel) c706trl_closed c706trr_closed
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 1315421397
noncomputable def c707tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c707tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3c4ff1ffc40f1f333fcc00c4cf1
noncomputable def c707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c707tll c707tlr
noncomputable def c707trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcdff34c02fc34ccdf03430d3c37ccd
noncomputable def c707trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcfef0f8f3efcfbffe
noncomputable def c707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c707trl c707trr
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tll_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tll.values = true := by
  decide +kernel
theorem c707tlr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tlr.values = true := by
  decide +kernel
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c707tll c707tlr (by decide +kernel) c707tll_closed c707tlr_closed
theorem c707trl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707trl.values = true := by
  decide +kernel
theorem c707trr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707trr.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c707trl c707trr (by decide +kernel) c707trl_closed c707trr_closed
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
