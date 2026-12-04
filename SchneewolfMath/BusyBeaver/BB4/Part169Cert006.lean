import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c360M : Machine 4 := unpackMachine4 714717237
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303c430cc3c333f0cccc0c0c00c000c300300c0c3c00c
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f30cfcf33f330008300e003f4c0fdf03f7300e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 714717257
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc033c00c3c030000c000c03030cc0c3000c
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f1c03c70031cc333f0cc000c7c031
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c361tll c361tlr
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcfc3f33cfcc03f33c3cff0f3c0fcc30f3cc008300e3000800fdc03f7c0fd0c00b30f3
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 714717337
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0fcf0c2c00b3023038ccc03c4f3000c0c300c300fd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 714717357
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ccc03c4c0c00c0c303cc0f0c
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf0e03cf0c203f7002cc08c0e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 714717377
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30c38f0ec30b3020308c0e03f4ccc03c433000c0c303cc3002
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 714717537
noncomputable def c365tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14c6563baa85318004aaa14cb8012aa8000b58eeaa00006eb1da400000000600000563b18000006ac76900028006aa8
noncomputable def c365tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x554ab1de42ab31dd62f18acc7758bcbab31dd62f2eac82558bc001203562f0aac82558bc62b209562f0004c7758bc
noncomputable def c365tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1429106571944) c365tlll c365tllr
noncomputable def c365tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa60255bb100011d8ca0400000d579500011dd5e559756eb1de465d52ac77900556eb1de46315bac77900000003281
noncomputable def c365tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a991dd5f758a602557ddba980955f76ea64775bb1ba980956ec4aa64775bb162991dd6ec4aa602557dd
noncomputable def c365tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693830175665) c365tlrl c365tlrr
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702227549668) c365tll c365tlr
noncomputable def c365trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa602556462a9803559198a600d5646ba980355918002d63b50eba991dd5f740550000302000a00014398c5000091a
noncomputable def c365trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14cb801255665d400025294c600065565318004955aea64775646ba980955918aa6477564662991dd59198c5000094a
noncomputable def c365trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693830174278) c365trll c365trlr
noncomputable def c365trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c56eb166e63152ac59b99754ab166e0155bac59b99751ab166e532f58ed5580551ab166e63146ac59b80554ab166e
noncomputable def c365trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65d5babf2cc0556eafcb36315babf2cd8c54aafcb300006abd20c0006eaf48301552abf2cd9754aafcb3
noncomputable def c365trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749509936750) c365trrl c365trrr
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427630175574) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693902657501) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1dc77504aa03540096eb195626ac40030000), (unpackWindows 10 3 5 0x14cba98cba98c530aa632ea631402a80028000), c365t⟩
theorem c365tlll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlll.values = true := by
  decide +kernel
theorem c365tllr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tllr.values = true := by
  decide +kernel
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1429106571944) c365tlll c365tllr (by decide +kernel) c365tlll_closed c365tllr_closed
theorem c365tlrl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlrl.values = true := by
  decide +kernel
theorem c365tlrr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlrr.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693830175665) c365tlrl c365tlrr (by decide +kernel) c365tlrl_closed c365tlrr_closed
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702227549668) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trll.values = true := by
  decide +kernel
theorem c365trlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trlr.values = true := by
  decide +kernel
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693830174278) c365trll c365trlr (by decide +kernel) c365trll_closed c365trlr_closed
theorem c365trrl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trrl.values = true := by
  decide +kernel
theorem c365trrr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trrr.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749509936750) c365trrl c365trrr (by decide +kernel) c365trrl_closed c365trrr_closed
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427630175574) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693902657501) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 714717557
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fdc008c0e3ff00f100c0c3033f00fd
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 714717577
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383f30038c0e03380fd0008cfc00c0c3003c7002
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8458717217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0e0fcf3c2cc0b0c23038ffd03f4cfd3cc003030c033003c7002
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 11018717217
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0e0fcf3c2cc0b0c2303b00233f4ffd03c403030c0f3003f4302
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 21258717217
noncomputable def c370tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000b57eeaa15c855fbaa8572f57eeaa15c80012aa80000000060000055fb180000a001aaa15cb8012aa8
noncomputable def c370tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20acbf757b5bab20955ed4004bf757b52ab2fdd5ed4aac82557b500000355a540003f7569500120355ed60ac82557b5
noncomputable def c370tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66466433) c370tlll c370tllr
noncomputable def c370tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eae02556ddbab8fdd6f04aae02556dd82b80955b74aae3f75bc12ab80956f060ae0255bc1bab80956f060ae3f75bc1
noncomputable def c370tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82b803560fb905000091a2ab803560f8002800050e82b8fdd5b76eae3f756dd01540000c08002d5fb50e
noncomputable def c370tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733969077981) c370tlrl c370tlrr
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207467587509) c370tll c370tlr
noncomputable def c370trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15c80006556bab8fdd60fb905000094ae5d40002528aae3f7583e2ab809560fa0ae025583ebab809560fa0ae3f7583e
noncomputable def c370trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39754aafe6ee5d46abf9b80554aafe6ee4152abf9b80551aafe6e572e00495595c855fb556572f57ed55b9051aafe6e
noncomputable def c370trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1496796177750) c370trll c370trlr
noncomputable def c370trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39754aafde70001babf69c0554aafde7e4152abf79c0006ead483e415babf9bb9756eafe6e00006ab520c0001aafda7
noncomputable def c370trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5d5bab73cc0556eadcf3e415bab73cf9054aadcf3e415babf79f9756eafde701552ab73cf9754aadcf3
noncomputable def c370trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22933077479) c370trrl c370trrr
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22933077614) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207804573758) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afdbf7504aa03540096eaf955e6abc0030000), (unpackWindows 10 3 5 0x2eae415c2ab8ae5d5c872eae41402a80028000), c370t⟩
theorem c370tlll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlll.values = true := by
  decide +kernel
theorem c370tllr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllr.values = true := by
  decide +kernel
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66466433) c370tlll c370tllr (by decide +kernel) c370tlll_closed c370tllr_closed
theorem c370tlrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrl.values = true := by
  decide +kernel
theorem c370tlrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrr.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733969077981) c370tlrl c370tlrr (by decide +kernel) c370tlrl_closed c370tlrr_closed
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207467587509) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trll.values = true := by
  decide +kernel
theorem c370trlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlr.values = true := by
  decide +kernel
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1496796177750) c370trll c370trlr (by decide +kernel) c370trll_closed c370trlr_closed
theorem c370trrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrl.values = true := by
  decide +kernel
theorem c370trrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrr.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22933077479) c370trrl c370trrr (by decide +kernel) c370trrl_closed c370trrr_closed
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22933077614) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207804573758) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 23818717217
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40fd33f4f3000c0c300cc00f1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf0e0fcf3c2cc0b0c20f08c0e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 8522717217
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f430fd033f43cf10c3c40cf1003f4ff3033cc03f303c0c00030300c0303003cc000f1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0f33803f33fc38cf0e0fc3830ce0c03bc3c23003b03c23000bc00230f08f00e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 11082717217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c002c0008c002003f400f10c3c430fd0f0c00c30330c03030000c0c0303c0c0fc30
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0c33803f30f038f00e33038fc0e30038cf02f3c080f023300bcc02c3c08300e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 4 3 2 0x3c3300), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 21322717217
noncomputable def c374tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x56ab36e66a009acdb99a855eb36e66a15774db99a8000b36e66a00974db99a8569d36e66a157a80109a8569c00426a009a80109a8025c00426a00000000180000136e460000280069a855dc00426a15aa80109a8
noncomputable def c374tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaad3733ab972aedcceae6aabb733ab90012dcceae5cad0213ab9aab4084eae4aabb733ab9aaae084eae4aab8213ab972ae084eae400037336950000dc8ca0400000d36950012084eae4aad0213ab9
noncomputable def c374tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c374tlll c374tllr
noncomputable def c374tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aad37336d52ab4dccdb55cad37336d572aedccdb54004b7336d52aaedccdb56aabb7336d572b4084db56aab82136d52ab4084db54aab82136d5aab4dcceae400482136d572ae084db56aad02136d5
noncomputable def c374tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaad373373672aedccdcdaaabb7337360012dccdcd9cad0213736aab4084dcd8aabb733736aaae084dcd8aab821373672ae084dcd92e5000081a000a0001438002cdb950e0012034dcd8aad0213736
noncomputable def c374tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c374tlrl c374tlrr
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970642565817) c374tll c374tlr
noncomputable def c374trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26b36e55395774db954e569d36e55395aa801054e026a004153957a801054e025d36e5539577001054ed5540002108097000654e4d54000210aaad3733736bb94000210b4e50000842bd5400021095a7001054e
noncomputable def c374trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3555666dd664d5599b759af55666dd66bb9599b7598055666dd664b9599b759b4e5666dd66bd5509b759b4e5426dd664d5509b75992e5426dd6656ab36e5538055426dd66bb9509b759b555426dd66
noncomputable def c374trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476073854286) c374trll c374trlr
noncomputable def c374trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1355666dcdfbb9599b737f4e5666dcdf015599b737ef55426dcdfd55509b737d2e5666dcdfd39509b737d2e5426dcdfbb9509b737c000666dca7000199b520c000426dca7015509b737d355426dcdf
noncomputable def c374trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3555666dbeb4d5599b6faef55666dbebbb9599b6fac055666dbeb4b9599b6faf4e5666dbebbd5509b6faf4e5426dbeb4d5509b6fad2e5426dbebd55599b737c055426dbebbb9509b6faf555426dbeb
noncomputable def c374trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3252739824863) c374trrl c374trrr
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27710595) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970642564918) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4db96e66084c0698010ccdb09b40030000), (unpackWindows 22 3 5 0x2aad395a2ab5555dcab955756aaabd409aab4e55dc04bb5555eaa4d55a72aee525ca015400240028000), c374t⟩
theorem c374tlll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlll.values = true := by
  decide +kernel
theorem c374tllr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tllr.values = true := by
  decide +kernel
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c374tlll c374tllr (by decide +kernel) c374tlll_closed c374tllr_closed
theorem c374tlrl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlrl.values = true := by
  decide +kernel
theorem c374tlrr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlrr.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c374tlrl c374tlrr (by decide +kernel) c374tlrl_closed c374tlrr_closed
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970642565817) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trll.values = true := by
  decide +kernel
theorem c374trlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trlr.values = true := by
  decide +kernel
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476073854286) c374trll c374trlr (by decide +kernel) c374trll_closed c374trlr_closed
theorem c374trrl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trrl.values = true := by
  decide +kernel
theorem c374trrr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trrr.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3252739824863) c374trrl c374trrr (by decide +kernel) c374trrl_closed c374trrr_closed
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27710595) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970642564918) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23882717217
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf133cc03f303fcc0f030000c0c0300c0c00f30
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300083cfdc000830fd033c43cf1003f40cfd
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038cfc2f3f080fc2c0f08c3c2f0f0b0fc2
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3cce00fccff0e3c038cf0e0fc3830ce
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 9866717217
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00833d03f40f100c0c303cc003d
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3c0f3c308c0e3c383f3
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 11146717217
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c383f330380c2c30830ec0080f103f433000c0c303cc3302
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 16266717217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc008c0e0fcfc3d00c0c3003c40fd
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 17546717217
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb00233f40fdc3f7cfd33c40f1c3c4c3000c3030f0c3cf1
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3fcc3f3cfcccce303bc0ef33bff3
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 23946717217
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccff30380ce0f38002c0080f100c0c3003f400e
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1034717217
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aac0213ab92ab0084eae5cac0213ab90000034da5400000032810000d48ca0400036f3695561d36de6a158a80109a8000b36de6a000280069a8000000006000004da9180561c00426a158acdb79a8
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15469b7098055426dc26000b36a54380550000302000a000143b0e5000081a72b0dbcdb56aac02136d52ab0dbcdb54aac02136d572b0dbceae6aac36f3ab972b0084db56aac36f36d5
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733423286969) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15874db754e561c004153958a801054ec554000210aaac36f3736c3940002109587000654e2ab0dbcdcd9cac0213736aab0084dcdaaac00d37362ab0034dcd9cac00d37362ab0084dcd9cac36f3736
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc39579b6f8f1555e6dbe3c55509b6f8c055426dbe3c39509b6f8c0555e6dbe3000069b520f0e55e6dc5ec55579b717b0e5426dc5ec39469b717b1551a6dc5ec55509b71780005e6d483
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480368813390) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22916029478) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136ddb79821301a60042f36c26d34db36a40030000), (unpackWindows 10 3 5 0x2aac39582ab0ac5558762aac39402a80028000), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733423286969) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480368813390) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22916029478) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1098717217
noncomputable def c382tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4da9281000176a4a05d8a80109a8ae2a00426a00000003281761c00426a2b8700109a80000000060000280069a82e1c00426a0b8a80109a8
noncomputable def c382tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30ec5db7ab9c57176deae70ec4db7ab9c57136deae405c5db7ab9c3b0084eae715c0213ab9000136dda540005db76950170084eae405c4db7ab9
noncomputable def c382tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 865941) c382tlll c382tllr
noncomputable def c382tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050ec394000206b0ec5db76d5c57176ddb540550000302c3b136ddb5715c4db76d5c3b0084db5715c02136d5017136ddb5405c5db76d5
noncomputable def c382tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30ec4db7736c57136ddcdb0ec0213736c570084dcd805c4db7736c3b0034dcdb15c00d3736000b09b7098002b6edc260170034dcd805c0213736
noncomputable def c382tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698801190) c382tlrl c382tlrr
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24698238677) c382tll c382tlr
noncomputable def c382trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b87001054e2e2a004153ab87000654e2e1c0041539d87001054ec5540002108b87000654ec3b176ddcdb15c5db7736c3940002109d87000654e
noncomputable def c382trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b87426dc5e2e2b09b717ab8a9a6dc5e2e1d09b7179d87426dc5eae1c69b7178b8a9a6dc5eae2a0041538b871a6dc5e761c69b7179d8a9a6dc5e
noncomputable def c382trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2030043202894) c382trll c382trlr
noncomputable def c382trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c26dbe32e1d09b6f8eb8ab6edc5e000069b520c00036ed483ae1cdbb7178b8ab6edc5eae2b09b7178b8736edc5e761cdbb7179d8ab6edc5e
noncomputable def c382trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d8ab6edbe3ae2adbb6f8dd8736edbe3ae1cdbb6f8cb8ab6edbe3ae2b09b6f8c002b6edbe3ae1d09b6f8cb8ac26dbe3762b09b6f8cb8736edbe3
noncomputable def c382trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2029173267427) c382trrl c382trrr
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2030112791646) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24794330934) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2edbcdb70426034c00836ed84da69b40030000), (unpackWindows 11 3 5 0x18ae30ec00b8ae2aec54b8ad70e761c5c380028000), c382t⟩
theorem c382tlll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlll.values = true := by
  decide +kernel
theorem c382tllr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tllr.values = true := by
  decide +kernel
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 865941) c382tlll c382tllr (by decide +kernel) c382tlll_closed c382tllr_closed
theorem c382tlrl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlrl.values = true := by
  decide +kernel
theorem c382tlrr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlrr.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698801190) c382tlrl c382tlrr (by decide +kernel) c382tlrl_closed c382tlrr_closed
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24698238677) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trll.values = true := by
  decide +kernel
theorem c382trlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trlr.values = true := by
  decide +kernel
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2030043202894) c382trll c382trlr (by decide +kernel) c382trll_closed c382trlr_closed
theorem c382trrl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trrl.values = true := by
  decide +kernel
theorem c382trrr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trrr.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2029173267427) c382trrl c382trrr (by decide +kernel) c382trrl_closed c382trrr_closed
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2030112791646) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24794330934) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1162717217
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c383f3cf0b0c20f08c0ec0080f103f433000c0c303cc3302
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1226717217
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3c008c0e03c403030c00fd
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 11914757217
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00ff008c0e000cc0d0334c3100c0c3003c7002
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 24714757217
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00bc023034f0d0334c313cc433000c0c303cc00f1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff303030f0c33038f0efc0b0c2f30b003
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 8266757217
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc03303700200c0c3103c7c02
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 21066757217
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000200fc4c00d0c0343031000c000f0300c400f1
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc000cc0030c00c300ecc008f0023003830ce
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 21194757217
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3fc7ff10fc40f1c3c73f130c4031c0c40f000c0c30c3c3c31
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00cf033333b00e303bcce3008002c0080cd3037c0dc337c02
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 12554757217
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16e0abee86e8b82afba100000abd85400000032810000a88ca040028006ba1ba300055ec117400157b0bdd00055ec000280157b00000000060000055511802dd00055ec005402b57b0
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xba30001af84b7402afbe145d0001af8405402b265d2dd0001af86f740006be1bdd00049974b74001265d45d00049974002d6afba145ee0abee86f7b82afba1000a0049976e8c001265d
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789068839841) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2dee00550f917b801543e2a3000574aae8b800091a462e000246ae8b801543e000b554503918c0000302000a00010380540000302bdd00abef8405402babe1ba300000c0805b800091a
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11860000acb2a180056b2c0560000acb00000aaa2cc006001553fba180002b2ee8c0000c562dd000571591740000c56016e0ad50f805402aac46bdd00003158a8b801596a
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967272510) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1199372434401) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2b5002b55441550000), (unpackWindows 12 3 5 0xba317bdd17b96f7ba2e02def7422e82dd002a00028000), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789068839841) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967272510) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1199372434401) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 25354757217
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa001ae8400000032810000b88ca0400002af615bdd00055ec317400157b0000000006000005571180000a0055ec118d00157b0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a300abefa6f740006be1c5d0001af8518d0006be1bdd00049977174001265dc5ee0abee8518b82afba1000a004997518d001265d
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262970002337) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc5ee00550fb1ab800091a2a3000574baf7b801543e000b55c503805b800091aba300000c0b1ac0000302000a000103ae8b800091a
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31a60000acb001800556fc0560000acbba180002b2d18d0000c5601500aaf11af740000c56c5d0000315800002ab8b3
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205677937726) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579074) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2b55c41558000), (unpackWindows 10 3 5 0x118d1518462f8bdef7be2e8bdd002a00028000), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262970002337) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205677937726) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579074) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 8906757217
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0b0c2c00bc02cc080f13034c3100c03303cc4f0d
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30f3f0f333cf3f33c3b033cf0bfc2303b333
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 21706757217
noncomputable def c393tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x318c00105550001768ca040028006aa1000a00415540000003281000000006000004ded18000017bb46000003da3281
noncomputable def c393tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cded40ec6300000c0b58c0000302000a00010391ac0006ae146b0004155718c0006ae1d630001ab840540000302
noncomputable def c393tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3679713297749) c393tlll c393tllr
noncomputable def c393tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8d0013c3e01517bdf4db18c0013c3ed630004f0f8054026fd36016a000206b18a800081ad62a00020680543ef7d36
noncomputable def c393tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a3537df17b58c4df7c5e46b137df1791ac026fc5e46b0000313b18c026fc5ed63009bf17b18c4df7c5e
noncomputable def c393tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404835327054) c393tlrl c393tlrr
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770626574) c393tll c393tlr
noncomputable def c393trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ef769746b17bdf178a8d5ef7c5e000009bda5f18c5ef7c5ed630fbdf1791ac3ef7c5e2a34fbdf17b58c5ef7c5e
noncomputable def c393trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd614000270c05500009c3c614000270f58c00137ab000b7bdee8c00280137abc630004dead1ac00137ab
noncomputable def c393trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737115043) c393trll c393trlr
noncomputable def c393trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x358c3ef7be346b137def8ca8d4df7be3c630fbdef8f18c4df7be3d63009bef8d1ac026fbe32a3409bef8f58c4df7be3
noncomputable def c393trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1517bdefac0544df7beb0150fbdefad1ac5ef7be32a34fbdef8f18c5ef7be3d6317bdef8ca8d5ef7be3
noncomputable def c393trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1214468029411) c393trrl c393trrr
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404837878755) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404901350494) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbdeefbde6fb801304df7bb66f68000), (unpackWindows 7 3 5 0x54691ac6b18c63002a00028000), c393t⟩
theorem c393tlll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlll.values = true := by
  decide +kernel
theorem c393tllr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tllr.values = true := by
  decide +kernel
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3679713297749) c393tlll c393tllr (by decide +kernel) c393tlll_closed c393tllr_closed
theorem c393tlrl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlrl.values = true := by
  decide +kernel
theorem c393tlrr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlrr.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404835327054) c393tlrl c393tlrr (by decide +kernel) c393tlrl_closed c393tlrr_closed
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770626574) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trll.values = true := by
  decide +kernel
theorem c393trlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trlr.values = true := by
  decide +kernel
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737115043) c393trll c393trlr (by decide +kernel) c393trll_closed c393trlr_closed
theorem c393trrl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trrl.values = true := by
  decide +kernel
theorem c393trrr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trrr.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1214468029411) c393trrl c393trrr (by decide +kernel) c393trrl_closed c393trrr_closed
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404837878755) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404901350494) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 74773297
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 266773297
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 586773297
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 714773297
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d03340f130c4f313034cf03fc033000c0c303cc000c
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc333ff08c0e3c3b0c2f30b302c00bc02fc0b3c2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 906773297
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4c0c00c000cc033c0c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccc0ef037002f008033
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1226773297
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcfc02303803303c4c0d00c000c30c7002
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 74773397
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 138773397
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038003c008c02f0080f1003403100c000c30c4c0d
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 202773397
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e000cc02000b002f0080f1003403100c000c30c4c0d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 266773397
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 394773397
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 458773397
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038003c008c02f0080f1003403100c000c30c4c0d
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 522773397
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e000cc02000b002f0080f1003403100c000c30c4c0d
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 586773397
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 714773397
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34f3103c4c0d3cc000c00c0c300cc0c31
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f308c0e3c3bf02c00bc02cc0b0c2
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 778773397
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00bc0230380f100c000c30c4c0d
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 842773397
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cf002300bc0203c400d00c000c30c4c0d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 906773397
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff0330c03800330c0cc300d300083031000c0000c003c4f002
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1034773397
noncomputable def c412tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c4c0310c0c4cc31003c0000c000c0303000cc00c0c
noncomputable def c412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd330343c0d0cc34c00d003c40cf100fc4300d
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c412tll c412tlr
noncomputable def c412trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc08fc02c0c08c302c3008cc023000b30023c00b3c02
noncomputable def c412trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f038330e0c338300e30308f0c230038cc0e
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c412t⟩
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  decide +kernel
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1098773397
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00bc0230380f100c000c30c4c0d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1162773397
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c0d0c34f0d0cc4f3100c000c30c40f1
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f308c0e3c3b0c2cc0bf020308cc2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 1226773397
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcfc02303803303c4c0d00c000c30c7002
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 74773497
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4c3c00c303000f3c3c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300fc023037c0dc008c0e
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 266773497
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300cc0ec00bc02000c0f1c3c703c00c003c30c4c0d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 714773497
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4f3cfcf0c3130f3c3c00c3c3000f033c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3c00bc02f034ccdf334c0e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 906773497
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33f00bc0dc008c0e03c4c31f0c4c3c00c003cf0f0c0d
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 74773597
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c00bc0230380f100c003c30c4c0d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 138773597
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f002f008c0e03c400d00c003c30c4c0d
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 202773597
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380c3f00b002300800e30340f1003403100c003c30c4002
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 394773597
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13034c3100c033000f0f31
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0e3c3b0c2f00b302fc0bcc2
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 458773597
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c4c0d0c3433100c003c30c4f31
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f308c0e3c3b0c2f00b302fc08cc2
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 522773597
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00800d3034f0d30c4f3100c003c00c40f1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc23038f0e3c0bf02f008302cc0b0c2
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 586773597
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023034f0dc008f3100c003c30c40f1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0cc0efc0b0c2f308f0e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 778773597
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00bc0230380f100c003c30c4c0d
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 842773597
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00bc0230380f100c003c30c4c0d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
