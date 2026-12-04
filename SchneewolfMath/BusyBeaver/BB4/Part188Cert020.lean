import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c2989M : Machine 4 := unpackMachine4 17994247217
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff080020f0b3c2c3c4cf100c303003c7cf1
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc003f00cc3fcf38fce033b0ce0f3bfce
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 17997447217
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3c43c2cf0b0f100c303003c4cf1
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fffce0f3b3ce3f3bc03
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 18003847237
noncomputable def c2991tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc3ae2cf20f5cdb8b3c002136e2cf0cf5cdb8b3c00000000601eb40000180000d36e2cf16f5cdb8b3c
noncomputable def c2991tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aed59b678010b366d9e001ad59b678006b366d9e05bd63ae2cf20f58eb8b3c00203ae2cf1ebb366d9e0
noncomputable def c2991tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890550061884) c2991tlll c2991tllr
noncomputable def c2991tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x83d63acdb64cf58eb36d95bd63acdb640084db36d95bd736cdb660f5cdb36d9000c3acdb640034db36d95bd6000ea860f58003aa10000000ca0406b00759e07aec01d678010b00759e033d6000ea84cf5cdb36d9
noncomputable def c2991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71762893280) c2991tll c2991tlr
noncomputable def c2991trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5bd6000100c000566d84233d6000100c1078075c2e019e01d70b9eb78075c2e0000d9b6109eb7d66dc2e041ed9b70b8067d66dc2e019ed9b70b800000653020000d9b6068000566d81a7aded9b70b8107d66dc2e
noncomputable def c2991trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x83d6000df5c10780755cf5bd6000df5c107d66d5cf041ed9b573deb7d66d5cf7ade01d573c0080eb37b75bd63acdede0f58eb37b783d736cdeddeb7800058f000c000de5d6f5cdb37b7002136cdeddeb7b66d5cf
noncomputable def c2991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783071119) c2991trl c2991trr
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162898649) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d4759cdb3acdad9b40018000), (unpackWindows 9 3 5 0x10041ef5bc067c1eb5bd667ac0030000), c2991t⟩
theorem c2991tlll_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlll.values = true := by
  decide +kernel
theorem c2991tllr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tllr.values = true := by
  decide +kernel
theorem c2991tll_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890550061884) c2991tlll c2991tllr (by decide +kernel) c2991tlll_closed c2991tllr_closed
theorem c2991tlr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlr.values = true := by
  decide +kernel
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71762893280) c2991tll c2991tlr (by decide +kernel) c2991tll_closed c2991tlr_closed
theorem c2991trl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trl.values = true := by
  decide +kernel
theorem c2991trr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trr.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783071119) c2991trl c2991trr (by decide +kernel) c2991trl_closed c2991trr_closed
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162898649) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 18003847257
noncomputable def c2992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0c003c43f0ccfc30ff0cc3c30cf0c000c3c03003c33cf0c
noncomputable def c2992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c203f0803c2c0f08c3c2c0fc4c3f13c3c7f0f100fc7c3f1
noncomputable def c2992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2992tll c2992tlr
noncomputable def c2992trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ce3c00c33ceccf38f3cecff08ffc233f0bcfc20ff0bffc2
noncomputable def c2992trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffc03ffc0ffcc3ffc03fc30ff0c0fcf03f003ff30ff
noncomputable def c2992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2992trl c2992trr
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2992t⟩
theorem c2992tll_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tll.values = true := by
  decide +kernel
theorem c2992tlr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tlr.values = true := by
  decide +kernel
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2992tll c2992tlr (by decide +kernel) c2992tll_closed c2992tlr_closed
theorem c2992trl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trl.values = true := by
  decide +kernel
theorem c2992trr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trr.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2992trl c2992trr (by decide +kernel) c2992trl_closed c2992trr_closed
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 18003847277
noncomputable def c2993t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33ce3c00c303f003c4f0f1000c3c03003c3003c2
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2993t⟩
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993t.values = true := by
  decide +kernel
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 18003847297
noncomputable def c2994tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26ba36fa6c036283be9b01d8a0efa6c082e8dbe9b020ba0efa6c0000000006020b400001809ad000006026ba0efa6c0
noncomputable def c2994tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ce736fac4c000cdbeb13006736fac4c339cdbeb130ce70efac4c7628dbe9b000030efac4c019c3beb131ce70efac4c
noncomputable def c2994tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 930454939328) c2994tlll c2994tllr
noncomputable def c2994tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29058003ba136297d36171d8a5f4d85c0000000ca060ba5f4d85c9ae8000e170d8a000385c7628000e1726ba5f4d85c
noncomputable def c2994tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17480077d2e33b17d36f45cec5f4dbd100000194c09d35df4dbd174d6000ee86905df4dbd134d77d36f4406c5f4dbd1
noncomputable def c2994tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907714509729) c2994tlrl c2994tlrr
noncomputable def c2994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248952264796) c2994tll c2994tlr
noncomputable def c2994trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x369b776201a7a6df4b8ce9e9b7d2e73a7a6df4b974869b7d2e01a601df4b8ce98077d2e73a601df4bb14869b7d2e
noncomputable def c2994trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17480efa5b7c520000163c069800058f000c000e65cd358000403339da6ddd89ce769b7762a416000100d748000058f
noncomputable def c2994trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27759703906) c2994trll c2994trlr
noncomputable def c2994trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ce75f4d9df73a6dbe96dc0675f4d9df339d7d3677f14836fa5b733a63be96ddce98efa5b75d20dbe96dcce9b6fa5b7
noncomputable def c2994trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cec69b7a6b74d7a6de9ac06c69b7a6b33b1a6de9adcec0077a6b74d601de9ac06c0077a6b33b001de9ae905e9b7a6b
noncomputable def c2994trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818975431275) c2994trrl c2994trrr
noncomputable def c2994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386597418423) c2994trl c2994trr
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386582203694) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xdbe877d69b700ef7d340018000), (unpackWindows 20 3 5 0x73b0676006c3b14362935d20ba39d333a6034f1482e90739c67380673a6b34d7482c0030000), c2994t⟩
theorem c2994tlll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlll.values = true := by
  decide +kernel
theorem c2994tllr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tllr.values = true := by
  decide +kernel
theorem c2994tll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 930454939328) c2994tlll c2994tllr (by decide +kernel) c2994tlll_closed c2994tllr_closed
theorem c2994tlrl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlrl.values = true := by
  decide +kernel
theorem c2994tlrr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlrr.values = true := by
  decide +kernel
theorem c2994tlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907714509729) c2994tlrl c2994tlrr (by decide +kernel) c2994tlrl_closed c2994tlrr_closed
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248952264796) c2994tll c2994tlr (by decide +kernel) c2994tll_closed c2994tlr_closed
theorem c2994trll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trll.values = true := by
  decide +kernel
theorem c2994trlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trlr.values = true := by
  decide +kernel
theorem c2994trl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27759703906) c2994trll c2994trlr (by decide +kernel) c2994trll_closed c2994trlr_closed
theorem c2994trrl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trrl.values = true := by
  decide +kernel
theorem c2994trrr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trrr.values = true := by
  decide +kernel
theorem c2994trr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818975431275) c2994trrl c2994trrr (by decide +kernel) c2994trrl_closed c2994trrr_closed
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386597418423) c2994trl c2994trr (by decide +kernel) c2994trl_closed c2994trr_closed
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386582203694) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 18003847337
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf58003aa133d63aceac5eb656759e00000000ca0400062d1281000c3ae2cf00034eb8b3c00000000601eb4000018000015c5a261eb600759e0
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf58eb865b33d73ae196c0030003797000d8b45e5c067d7165c7019f59d70b8cf5800040300000194c080005a25302019e01d70b8067800058f
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890617150129) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x275c0eb8ae2d59d403aceb31d678b440018000), (unpackWindows 4 3 5 0x19e67ac0030000), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890617150129) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 18003847357
noncomputable def c2996tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0c330f0cc0cc30000c0c030f00c3cc30
noncomputable def c2996tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0c3f0f0fc0ccf0f3cc0c0f0f03c3ccf0
noncomputable def c2996tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53040) c2996tlll c2996tllr
noncomputable def c2996tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3333cf0cf0333c30cf0033cc0c00c300f0c
noncomputable def c2996tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c4ff31003c4fc31f3f30f031030c4f331
noncomputable def c2996tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2996tlrl c2996tlrr
noncomputable def c2996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c2996tll c2996tlr
noncomputable def c2996trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3083ff13ffc433f1033c43cf13f3c4f3f1
noncomputable def c2996trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c3fce0c00c33ce0c3383cce00f380fce
noncomputable def c2996trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2996trll c2996trlr
noncomputable def c2996trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0cf0c33f30c3f033f00c33033cc0cff03
noncomputable def c2996trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc3f3f003fc3c3f000fc303f030fc333f
noncomputable def c2996trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65475) c2996trrl c2996trrr
noncomputable def c2996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2996trl c2996trr
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2996t⟩
theorem c2996tlll_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tlll.values = true := by
  decide +kernel
theorem c2996tllr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tllr.values = true := by
  decide +kernel
theorem c2996tll_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53040) c2996tlll c2996tllr (by decide +kernel) c2996tlll_closed c2996tllr_closed
theorem c2996tlrl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tlrl.values = true := by
  decide +kernel
theorem c2996tlrr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tlrr.values = true := by
  decide +kernel
theorem c2996tlr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2996tlrl c2996tlrr (by decide +kernel) c2996tlrl_closed c2996tlrr_closed
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c2996tll c2996tlr (by decide +kernel) c2996tll_closed c2996tlr_closed
theorem c2996trll_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996trll.values = true := by
  decide +kernel
theorem c2996trlr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996trlr.values = true := by
  decide +kernel
theorem c2996trl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2996trll c2996trlr (by decide +kernel) c2996trll_closed c2996trlr_closed
theorem c2996trrl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996trrl.values = true := by
  decide +kernel
theorem c2996trrr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996trrr.values = true := by
  decide +kernel
theorem c2996trr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65475) c2996trrl c2996trrr (by decide +kernel) c2996trrl_closed c2996trrr_closed
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2996trl c2996trr (by decide +kernel) c2996trl_closed c2996trr_closed
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 18003847377
noncomputable def c2997tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x83d73ae2cf00084eb8b3c000d3ae2cf0cf5ceb8b3c5bd73ae2cf16f58eb8b3c83d63ae2cf00030eb8b3c00000000601eb4000018033d63ae2cf00080eb8b3c
noncomputable def c2997tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ad95c5a78010657169e0041959d6781eb65a759e0041969d6781eb600759e0041801d67820f5e2d8b3c33d78b62cf16f5e2d8b3c00218b62cf1eb656759e0
noncomputable def c2997tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 908954428) c2997tlll c2997tllr
noncomputable def c2997tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5bd73aceac60f5ceb3ab183d63aceac40080eb3ab133d73aceac60f58003aa133d63aceac4cf58003aa104196c5a78000000032815bd6000ea856f58eb3ab1
noncomputable def c2997tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1078075c2e019f59d70b80005b1681a019e01d70b9eb78075c2e00218b4eac4000006530233d78b4eac56f5e2d3ab183d78b4eac4000571681a
noncomputable def c2997tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2230008497) c2997tlrl c2997tlrr
noncomputable def c2997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110535068128) c2997tll c2997tlr
noncomputable def c2997trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x159d61080005a75842019f6c5b0b9eb7db16c2e041f6c5b0b8067d716c2e7adf5c5b0b9eb7da75c2e041f59d70b8067da75c2e041f69d70b8107d716c2e
noncomputable def c2997trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x107d6755cf7adf69d573deb780755cf041e01d573deb7d6755cf019e000163deb7800058f00016c5a108cf580004035bd6000100c0030003797
noncomputable def c2997trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91318338) c2997trll c2997trlr
noncomputable def c2997trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x83d73acdf5c0084eb37d783d63acdf5c0080eb37d75bd73acdf5d6f580037d783d6000df5deb7db165cf7adf5c5973c107d7165cf041f6c5973d6f58eb37d7
noncomputable def c2997trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20f5e2d865b00218b6196e0f5ceb865b00213ae196d6f5e2d865b83d63ae196c0080eb865b83d78b4df5c00862d37d75bd63ae196d6f5ceb865b
noncomputable def c2997trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577833019351) c2997trrl c2997trrr
noncomputable def c2997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70827595215) c2997trl c2997trr
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110932868142) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62d89d703ae2d8b5716b4eb59d403ae2d39d663acc0018000), (unpackWindows 9 3 5 0x10041ef5bc067c1eb5bd667ac0030000), c2997t⟩
theorem c2997tlll_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997tlll.values = true := by
  decide +kernel
theorem c2997tllr_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997tllr.values = true := by
  decide +kernel
theorem c2997tll_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 908954428) c2997tlll c2997tllr (by decide +kernel) c2997tlll_closed c2997tllr_closed
theorem c2997tlrl_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997tlrl.values = true := by
  decide +kernel
theorem c2997tlrr_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997tlrr.values = true := by
  decide +kernel
theorem c2997tlr_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2230008497) c2997tlrl c2997tlrr (by decide +kernel) c2997tlrl_closed c2997tlrr_closed
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110535068128) c2997tll c2997tlr (by decide +kernel) c2997tll_closed c2997tlr_closed
theorem c2997trll_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997trll.values = true := by
  decide +kernel
theorem c2997trlr_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997trlr.values = true := by
  decide +kernel
theorem c2997trl_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91318338) c2997trll c2997trlr (by decide +kernel) c2997trll_closed c2997trlr_closed
theorem c2997trrl_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997trrl.values = true := by
  decide +kernel
theorem c2997trrr_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997trrr.values = true := by
  decide +kernel
theorem c2997trr_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577833019351) c2997trrl c2997trrr (by decide +kernel) c2997trrl_closed c2997trrr_closed
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70827595215) c2997trl c2997trr (by decide +kernel) c2997trl_closed c2997trr_closed
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110932868142) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 18003847397
noncomputable def c2998tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3300c0c3330cccc30f000c30300cc33f0
noncomputable def c2998tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3fc7ff10f08cf1c3333cc03c7cf1
noncomputable def c2998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2998tll c2998tlr
noncomputable def c2998trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0fcc3ff0fc03ff38003300cf03
noncomputable def c2998trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c2998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2998trl c2998trr
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2998t⟩
theorem c2998tll_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tll.values = true := by
  decide +kernel
theorem c2998tlr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tlr.values = true := by
  decide +kernel
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2998tll c2998tlr (by decide +kernel) c2998tll_closed c2998tlr_closed
theorem c2998trl_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998trl.values = true := by
  decide +kernel
theorem c2998trr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998trr.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2998trl c2998trr (by decide +kernel) c2998trl_closed c2998trr_closed
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 18003847477
noncomputable def c2999t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303ff303f003fcf0030cf3b33ce0c0fc33c23c3c403c233cf00030f00c00f3c003c733c2
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2999t⟩
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999t.values = true := by
  decide +kernel
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 18003847497
noncomputable def c3000t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc303fcc0fc33c3ccf38f003ccf0c03c2003c4f0f133cf00030f00c00f3c303f033ce
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c3000t⟩
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000t.values = true := by
  decide +kernel
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 18003847557
noncomputable def c3001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf13cfc7cffc003c4f0f1f03f3ccfc000c3c03003cf3c3fc
noncomputable def c3001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc303f0fcfc00ff3c00cf3c300f0833ce0ff38ffc3
noncomputable def c3001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3001tl c3001tr
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3001t⟩
theorem c3001tl_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001tl.values = true := by
  decide +kernel
theorem c3001tr_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001tr.values = true := by
  decide +kernel
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3001tl c3001tr (by decide +kernel) c3001tl_closed c3001tr_closed
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 18003847577
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0833c2033083cc2cf308c0fc003c40f3c000c3c03033cf0f0f1
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff303ff303f03cfccf3f0cf0f33c30cf3b33ce3c00c303f
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0xfcc3300), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 18003847597
noncomputable def c3003tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cccc30f000c30300cc33f0
noncomputable def c3003tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f3c4ff1ffc40f1fcf30fccff0cf1
noncomputable def c3003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3003tll c3003tlr
noncomputable def c3003trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0ff033f3bfcef00c0c3
noncomputable def c3003trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c3003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3003trl c3003trr
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3003t⟩
theorem c3003tll_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tll.values = true := by
  decide +kernel
theorem c3003tlr_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tlr.values = true := by
  decide +kernel
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3003tll c3003tlr (by decide +kernel) c3003tll_closed c3003tlr_closed
theorem c3003trl_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003trl.values = true := by
  decide +kernel
theorem c3003trr_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003trr.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3003trl c3003trr (by decide +kernel) c3003trl_closed c3003trr_closed
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 18007055217
noncomputable def c3004tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x42d59be78006b566f9e06aed59be781abb3e6f9e000000000601ab4000018001acf9be78010b3e6f9e0
noncomputable def c3004tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x335737e2cd60d58003aa1000d37e2cd4cd58003aa16aec01d678010b00759e00000000ca056d58003aa1
noncomputable def c3004tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28723075552) c3004tlll c3004tllr
noncomputable def c3004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x83563acdf64cd58eb37d95b563acdf640084df37d95b5737cdf660d5cdf37d9000c3acdf640034df37d983563ae2cd40080eb8b3533563ae2cd60d5cdf8b35002137e2cd40030eb8b355b563ae2cd4cd5cdf37d9
noncomputable def c3004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569221217077) c3004tll c3004tlr
noncomputable def c3004trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5b56000100c000566f8423356000100c1068075c2e019a01d70b9ab68075c2e0000f9be109ab6d66fc2e041af9bf0b8066d66fc2e019af9bf0b800000653020000f9be068000566f81a6adaf9bf0b8106d66fc2e
noncomputable def c3004trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8356000db5c10680755cf5b56000db5c106d66f5cf041af9bd73dab6d66f5cf6ada01d573c0080eb36bf5b563acdafe0d58eb36bf835737cdafdab6800058f000c000da5d6d5cdf36bf002137cdafdab6be6f5cf
noncomputable def c3004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514635663) c3004trl c3004trr
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162898905) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d4759cdf3acdef9bc0018000), (unpackWindows 9 3 5 0x10041ad5b4066c1ab5b5666ac0030000), c3004t⟩
theorem c3004tlll_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tlll.values = true := by
  decide +kernel
theorem c3004tllr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tllr.values = true := by
  decide +kernel
theorem c3004tll_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28723075552) c3004tlll c3004tllr (by decide +kernel) c3004tlll_closed c3004tllr_closed
theorem c3004tlr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tlr.values = true := by
  decide +kernel
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569221217077) c3004tll c3004tlr (by decide +kernel) c3004tll_closed c3004tlr_closed
theorem c3004trl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004trl.values = true := by
  decide +kernel
theorem c3004trr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004trr.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514635663) c3004trl c3004trr (by decide +kernel) c3004trl_closed c3004trr_closed
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162898905) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 18007063217
noncomputable def c3005tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f103c3403f1c0fc4c3f1c03c4f0f1000c3c030003c7f0f1
noncomputable def c3005tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c203f0803c2c0f08c3c2cfc34ff0d33c37cf0d0fc37ff0d
noncomputable def c3005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200461) c3005tll c3005tlr
noncomputable def c3005trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ce3c00c33ceccf38f3cecff08ffc233f0bcfc20ff0bffc2
noncomputable def c3005trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffc03ffc0ffcc3ffc03fc30ff0c0fcf03f003ff30ff
noncomputable def c3005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c3005trl c3005trr
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3005t⟩
theorem c3005tll_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tll.values = true := by
  decide +kernel
theorem c3005tlr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tlr.values = true := by
  decide +kernel
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200461) c3005tll c3005tlr (by decide +kernel) c3005tll_closed c3005tlr_closed
theorem c3005trl_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005trl.values = true := by
  decide +kernel
theorem c3005trr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005trr.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c3005trl c3005trr (by decide +kernel) c3005trl_closed c3005trr_closed
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 18007071217
noncomputable def c3006t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33ce3c00c303f3c3c40f0d000c3c030003c403c2
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3006t⟩
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006t.values = true := by
  decide +kernel
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 18007095217
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34eb8b3533563aceae400062d12813356000ea840030eb8b356adc01d6781ab756759e000000000601ab4000018000015c5a2600000003281
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcd58eb875b33573ae1d6c0030003697000d8b45a5c066d7165c7019b59d70b8cd5800040300000194c080005a25302019a01d70b8066800058f
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882027215545) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x275c0eb8ae2d59d403aceb31d678b440018000), (unpackWindows 4 3 5 0x19a66ac0030000), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882027215545) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 18007111217
noncomputable def c3008tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6add6c5a7801075b169e0041d69d6781ab757169e0041d5c5a781ab756759e0041d59d6781ab700759e000000000601ab40000180041c01d6781ab75a759e0
noncomputable def c3008tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b573ae2cd60d5ceb8b3500203ae2cd40034eb8b3533573ae2cd4cd58eb8b355b563ae2cd60d58003aa13356000ea856d58003aa1000c3ae2cd60d58eb8b35
noncomputable def c3008tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3008tlll c3008tllr
noncomputable def c3008tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b573aceae60d5ceb3ab983563aceae40080eb3ab933573aceae400862d8b3533563aceae56d5e2d8b35000d8b62cd4cd5e2d8b3583578b62cd56d58eb3ab9
noncomputable def c3008tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1068075c2e019b59d70b80005b1681a019a01d70b9ab68075c2e00218b4eae4000006530233578b4eae56d5e2d3ab983578b4eae4000571681a
noncomputable def c3008tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2230008505) c3008tlrl c3008tlrr
noncomputable def c3008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2230029109) c3008tll c3008tlr
noncomputable def c3008trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x159d61080005a75842019b6c5b0b9ab6db16c2e041b6c5b0b8066d716c2e6adb5c5b0b9ab6da75c2e041b59d70b8066da75c2e041b69d70b8106d716c2e
noncomputable def c3008trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x106d6755cf6adb69d573dab680755cf041a01d573dab6d6755cf019a000163dab6800058f00016c5a108cd580004035b56000100c0030003697
noncomputable def c3008trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91318338) c3008trll c3008trlr
noncomputable def c3008trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x83573acdb5c0084eb36d783563acdb5c0080eb36d75b573acdb5d6d580036d78356000db5dab6db165cf6adb5c5973c106d7165cf041b6c5973d6d58eb36d7
noncomputable def c3008trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20d5e2d875b00218b61d6e0d5ceb875b00213ae1d6d6d5e2d875b83563ae1d6c0080eb875b83578b4db5c00862d36d75b563ae1d6d6d5ceb875b
noncomputable def c3008trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569243084503) c3008trrl c3008trrr
noncomputable def c3008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70559159759) c3008trl c3008trr
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835786525742) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62d89d703ae2d8b5716b4eb59d403ae2d39d663acc0018000), (unpackWindows 9 3 5 0x10041ad5b4066c1ab5b5666ac0030000), c3008t⟩
theorem c3008tlll_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tlll.values = true := by
  decide +kernel
theorem c3008tllr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tllr.values = true := by
  decide +kernel
theorem c3008tll_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3008tlll c3008tllr (by decide +kernel) c3008tlll_closed c3008tllr_closed
theorem c3008tlrl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tlrl.values = true := by
  decide +kernel
theorem c3008tlrr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tlrr.values = true := by
  decide +kernel
theorem c3008tlr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2230008505) c3008tlrl c3008tlrr (by decide +kernel) c3008tlrl_closed c3008tlrr_closed
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2230029109) c3008tll c3008tlr (by decide +kernel) c3008tll_closed c3008tlr_closed
theorem c3008trll_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008trll.values = true := by
  decide +kernel
theorem c3008trlr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008trlr.values = true := by
  decide +kernel
theorem c3008trl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91318338) c3008trll c3008trlr (by decide +kernel) c3008trll_closed c3008trlr_closed
theorem c3008trrl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008trrl.values = true := by
  decide +kernel
theorem c3008trrr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008trrr.values = true := by
  decide +kernel
theorem c3008trr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569243084503) c3008trrl c3008trrr (by decide +kernel) c3008trrl_closed c3008trrr_closed
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70559159759) c3008trl c3008trr (by decide +kernel) c3008trl_closed c3008trr_closed
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835786525742) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 18007151217
noncomputable def c3009t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303ff303f003fcf0030cf3b33ce0c0fc33c233cf403c23c3c40030f00c000f103cf733c2
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c3009t⟩
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009t.values = true := by
  decide +kernel
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 18010247217
noncomputable def c3010tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1e71ba5b809dc4a46e01e72091b809dc8246e02770345b480000000c00b2000030039c0d16d21e71291b80
noncomputable def c3010tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x239e96e97101e91ba5c639e46e97101ea5ba5c403916e9710000031404d2c00d12164b003448639d16e971
noncomputable def c3010tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 169411763072) c3010tlll c3010tllr
noncomputable def c3010tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1ba5e7a000824796a39d14a46600082479e8019149436000494386863434522e9d90d148b8001ba563a
noncomputable def c3010tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x9e34a4827968d29209e7a34a4827807a98248e01e920923a39e48248e016a60923a39e98248e
noncomputable def c3010tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1514677390) c3010tlrl c3010tlrr
noncomputable def c3010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 3229186) c3010tll c3010tlr
noncomputable def c3010trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2764000b0f34b000200d92c00080318d0002c3de8dba609e7a3824827a78e09209e5a36e9827a78dba609e
noncomputable def c3010trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x168e09276f5a34a49dbde8d29276f9e34a49dbde8c34676f8e7003651c039149c535a30d19dbe78c34676f
noncomputable def c3010trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 402705687) c3010trll c3010trlr
noncomputable def c3010trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x239e981c9301e920724e39e481c9301ea60724e78dba676f9e38249dbd68dba676f7a36e99dbe39d149c93
noncomputable def c3010trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x8e7a5b8e9c05a96e3a701ea5b8e9c07a46e3a701e45b8e9e39d16e3a701691b8e9e39e46e3a7
noncomputable def c3010trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1494672295) c3010trrl c3010trrr
noncomputable def c3010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 131231983471) c3010trl c3010trr
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 96872243358) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x6e98244a4a60920a5b91b45b4520d1003000), (unpackWindows 13 2 6 0x8e79e37a35a301e9d901600e18d64b34b006000), c3010t⟩
theorem c3010tlll_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tlll.values = true := by
  decide +kernel
theorem c3010tllr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tllr.values = true := by
  decide +kernel
theorem c3010tll_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 169411763072) c3010tlll c3010tllr (by decide +kernel) c3010tlll_closed c3010tllr_closed
theorem c3010tlrl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tlrl.values = true := by
  decide +kernel
theorem c3010tlrr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tlrr.values = true := by
  decide +kernel
theorem c3010tlr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1514677390) c3010tlrl c3010tlrr (by decide +kernel) c3010tlrl_closed c3010tlrr_closed
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 3229186) c3010tll c3010tlr (by decide +kernel) c3010tll_closed c3010tlr_closed
theorem c3010trll_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010trll.values = true := by
  decide +kernel
theorem c3010trlr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010trlr.values = true := by
  decide +kernel
theorem c3010trl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 402705687) c3010trll c3010trlr (by decide +kernel) c3010trll_closed c3010trlr_closed
theorem c3010trrl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010trrl.values = true := by
  decide +kernel
theorem c3010trrr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010trrr.values = true := by
  decide +kernel
theorem c3010trr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1494672295) c3010trrl c3010trrr (by decide +kernel) c3010trrl_closed c3010trrr_closed
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 131231983471) c3010trl c3010trr (by decide +kernel) c3010trl_closed c3010trr_closed
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 96872243358) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 18019847337
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040005b5528101a601c2dd0d3e8e0d86434fad836190069c1b0b749add06c1b600033616d4c9adc01c1b6000042daa98000000006026b40000180000c385b530d3e8003864
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd358e1676b34d6d859dac0035b5599701a6000163c003000399701a70b6975c0698079eae01a706e7ab8000006530234d638372e4d35b60dcb90001aa94c08d358000403
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907714509985) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x216d36161c2d6d560d800706c1a38340018000), (unpackWindows 4 3 5 0x1a669ac0030000), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907714509985) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 18019847537
noncomputable def c3012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1fff00f133c7cfc0ff03f000c303033f0ffc
noncomputable def c3012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffe0ff8ffef00c0ff
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3012t⟩
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tl.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tr.values = true := by
  decide +kernel
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 18023063217
noncomputable def c3013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c20f0bccdc034ccd030b0f133c403100c303003c7cf1
noncomputable def c3013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00c03f30fcffefff83fe3f0bfc2cff8c03
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3013t⟩
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tl.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tr.values = true := by
  decide +kernel
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 18023071217
noncomputable def c3014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0bccd3034ccdc00b0f133c4c3100c303003c7cf1
noncomputable def c3014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc03fff800330fc3fecff80feff0b03ec3f8ffe
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3014t⟩
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tl.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tr.values = true := by
  decide +kernel
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 18023079217
noncomputable def c3015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08ccdf3343c2c3c4cf100c303003c7cf1
noncomputable def c3015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0fffff8c030ffb3fe3ffbc03
noncomputable def c3015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3015tl c3015tr
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3015t⟩
theorem c3015tl_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tl.values = true := by
  decide +kernel
theorem c3015tr_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tr.values = true := by
  decide +kernel
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3015tl c3015tr (by decide +kernel) c3015tl_closed c3015tr_closed
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 18023103217
noncomputable def c3016tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf9322c8d833e518b2360cf9006c8d833e4c8c62c0cf946318b033e438b2360cf90d918b033e516462c0cf900038b000000000601eb4000018033e401c62c0cf90e318b0
noncomputable def c3016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6e807166501ba3645994067c631cc9019e38c7324067b231cc933fa000d9940678071cc9019e3647324cf58003ca10001165aa6400032daa99000c365b4f4067c591cc9
noncomputable def c3016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3016tll c3016tlr
noncomputable def c3016trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30e39ebe000cc8e7af80005b5530200000194c0800032d5302019e01e7ab80030e2cb75000cc8b2dd406ec63166501ba38c599406eb231665019e01b2dd4003462cb75
noncomputable def c3016trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e365a5ac067c59696b019e38b256c067b22c95b019f18b256c00345967d7000ccb69f5c003000379733d6000100c067800058f000c3659f5c067806c95b
noncomputable def c3016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 878943934) c3016trl c3016trr
noncomputable def c3016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29735065189) c3016tl c3016tr
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xcb6a2cb0d968c62c8c4718c5911b2201c6316322c1c5801b00018000), (unpackWindows 4 3 5 0x19e67ac0030000), c3016t⟩
theorem c3016tll_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016tll.values = true := by
  decide +kernel
theorem c3016tlr_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016tlr.values = true := by
  decide +kernel
theorem c3016tl_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3016tll c3016tlr (by decide +kernel) c3016tll_closed c3016tlr_closed
theorem c3016trl_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016trl.values = true := by
  decide +kernel
theorem c3016trr_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016trr.values = true := by
  decide +kernel
theorem c3016tr_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 878943934) c3016trl c3016trr (by decide +kernel) c3016trl_closed c3016trr_closed
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29735065189) c3016tl c3016tr (by decide +kernel) c3016tl_closed c3016tr_closed
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 18023111217
noncomputable def c3017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ccdf334cf100c303003c7cf1
noncomputable def c3017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcffe3cfbf3e0ffbffe
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3017t⟩
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tl.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tr.values = true := by
  decide +kernel
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 18023143217
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcffe33fbcfe0ffbffe
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 18023151217
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0bcfdf0f4cfdf00b0f133c7c3100c303003c7cf1
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc03fffb00330fc3fecff8cfeff0bc3ef3f8ffe
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 18023159217
noncomputable def c3020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30ffc3ffff83fe3ffbc03f3f7cf133f40f100c303033c43c2
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3020t⟩
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  decide +kernel
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 18023183217
noncomputable def c3021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43c2f3f43fd3ff7cf10fc40f100c303033c4cfd
noncomputable def c3021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffef00c0ff
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3021t⟩
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tl.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tr.values = true := by
  decide +kernel
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 18023191217
noncomputable def c3022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fffff83fe3ffbc03f3f7cf133f40f100c303033c43c2
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3022t⟩
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  decide +kernel
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 18023199217
noncomputable def c3023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffbcfd0f083fe33c7cf100c303003c4cfd
noncomputable def c3023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3023t⟩
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tl.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tr.values = true := by
  decide +kernel
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 18026247217
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff0bc020f0b3c2c3c4cf100c303003c7cf1
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff003f00cc3fcff8ffe33fbcfe0ffbffe
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 18029447217
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffffef00fc3f0ffbcf10f080f100c303033c4ffe
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 18035847237
noncomputable def c3026t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f003fc33fe3c3c403c23c00c03cc03f30000c000c3c0300033000f1
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3026t⟩
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026t.values = true := by
  decide +kernel
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 18035847297
noncomputable def c3027tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff33cfcc0ff330fcc000c3c03003f30cfcc
noncomputable def c3027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0803c2c0f08f0f1fff3000f1c03c7f0f1
noncomputable def c3027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c3027tll c3027tlr
noncomputable def c3027tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fff03ff30fff30ffc03fc30ff00ffcf03ffc00c303ffcff833feccff8f3fe3c00c00ff
noncomputable def c3027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c3027tl c3027tr
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3027t⟩
theorem c3027tll_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tll.values = true := by
  decide +kernel
theorem c3027tlr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tlr.values = true := by
  decide +kernel
theorem c3027tl_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c3027tll c3027tlr (by decide +kernel) c3027tll_closed c3027tlr_closed
theorem c3027tr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tr.values = true := by
  decide +kernel
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c3027tl c3027tr (by decide +kernel) c3027tl_closed c3027tr_closed
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 18035847377
noncomputable def c3028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0800f13c3c400020033003cc000c3c030000300fcc
noncomputable def c3028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f0c0fc30c0fcf00300f0833fe0000c00c3
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3028t⟩
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tl.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tr.values = true := by
  decide +kernel
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 18035847397
noncomputable def c3029tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3300cc3303ccc3c03f000c303003c33f0
noncomputable def c3029tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffbff10f083fef3c43f1ff300f133c4ff1
noncomputable def c3029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3029tll c3029tlr
noncomputable def c3029trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffcc33f0ffc33c0ff03300fc030c0ccc3
noncomputable def c3029trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c3029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3029trl c3029trr
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3029t⟩
theorem c3029tll_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tll.values = true := by
  decide +kernel
theorem c3029tlr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tlr.values = true := by
  decide +kernel
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3029tll c3029tlr (by decide +kernel) c3029tll_closed c3029tlr_closed
theorem c3029trl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029trl.values = true := by
  decide +kernel
theorem c3029trr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029trr.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3029trl c3029trr (by decide +kernel) c3029trl_closed c3029trr_closed
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 18035847477
noncomputable def c3030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf08cfe33c7cf10fc4ffcfff03f000c30300ff00f1
noncomputable def c3030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffe0ff8ffef00c0ff
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3030t⟩
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tl.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tr.values = true := by
  decide +kernel
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 18035847497
noncomputable def c3031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f080f133c7cf10ff0ffc00c30300fc3ffc
noncomputable def c3031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffef00c0ff
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3031t⟩
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tl.values = true := by
  decide +kernel
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tr.values = true := by
  decide +kernel
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 18035847537
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f080f133c7cf10ff0ffc00c30300fc3ffc
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffef00c0ff
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
