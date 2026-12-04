import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c71M : Machine 4 := unpackMachine4 743093297
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030c0c030f330fccc3300c0ccc0c330f0cc00330000c33030c0cc33330
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c4f0f1fc3c70cf1003c4f031fc0c4f30c0cc33330cfcc3300f1
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303eff337f002cf337cccd0f334fccdc3337c0cd03337fcf1cf3c4fcf130334cccd
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccc0f3f03cf0cf3003ccc033f00ccf33e0ccfb333efccfb00f3
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 743093337
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c2fe571591f0b807e5646be03f2b970ad7f95ccc06be0ae2b971f0bf15c564000becd34d0ad2807ec98000bccd34d0000535218000000000600a64800018000019a6a450ad7f15ccc0
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6be0ae66f4daf80fd9bd32b5fecd21a8002d35268e2b5fccd21a9a5300004832b4a0000c08056ab99a3d015b9a69f240568fd9a150000000ca040006a43281694c000fc94002800068e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23219667585) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x7ef2b9c57334d0fd95733ecd399a53521f94ae280018000), (unpackWindows 7 3 5 0xd7c0ad780ad694c56940028000), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23219667585) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 743093357
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1880ca040568f578159baba56957005680002810000000ca04002eaf0c342b67a56aee0000431018000000000600a6480001802b4a01eae626ea807a55c
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6cdc3d5eb0db372b57ac3000b0c41a38ad9eaf0762694c000120db372b4ad552b4a0000c08056ab5784d694c000f494056de189c16cdc3d2b554002800068e
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98666517) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a56803d5e1856ae3d5e1886af056943d280018000), (unpackWindows 7 3 5 0x56cdb3700ad694c56940028000), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98666517) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 743093437
noncomputable def c74tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f003cc3ff300c3c0f330000c33030fc0c3f330
noncomputable def c74tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3f3f00ffc033f00f3c0fcf0ff3c0f3f0
noncomputable def c74tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c74tlll c74tllr
noncomputable def c74tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf0333c3ccf3fc3c3c0f3f03c3f0f0033c
noncomputable def c74tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c400f13c3c4f0310fcf0ff3cffcf3f031
noncomputable def c74tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c74tlrl c74tlrr
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c74tll c74tlr
noncomputable def c74trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc37fff1fc037f3f13f3c7fcf13cfc4fff1
noncomputable def c74trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf37fccd00f343ccdf0334f0cdfc334fccd
noncomputable def c74trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c74trll c74trlr
noncomputable def c74trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fbf0020c0f8ffcdfcf340fcd0ff37ffcd
noncomputable def c74trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cff3feffffbf0fefccf83f3effcfbfcfe
noncomputable def c74trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c74trrl c74trrr
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x3f3c3f00), c74t⟩
theorem c74tlll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlll.values = true := by
  decide +kernel
theorem c74tllr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tllr.values = true := by
  decide +kernel
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c74tlll c74tllr (by decide +kernel) c74tlll_closed c74tllr_closed
theorem c74tlrl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlrl.values = true := by
  decide +kernel
theorem c74tlrr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlrr.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c74tlrl c74tlrr (by decide +kernel) c74tlrl_closed c74tlrr_closed
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trll.values = true := by
  decide +kernel
theorem c74trlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trlr.values = true := by
  decide +kernel
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c74trll c74trlr (by decide +kernel) c74trll_closed c74trlr_closed
theorem c74trrl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trrl.values = true := by
  decide +kernel
theorem c74trrr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trrr.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c74trrl c74trrr (by decide +kernel) c74trrl_closed c74trrr_closed
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 743093457
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f1003c4f031fc0c430f13ccf0033c0ccf0f330000c33030fccc3f33c
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33ef00cff03e0c0f8f03e3ccf8fccdff337c0cd3f3c7fcf10f337f002
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 743093497
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c7c0cdfccf0333c3ccf0f031fc0f3f3303c0f3f030000c330303ccc0033c
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf3fc3cc30f33c3cc3cf3f00cff0020c0f8fccdfc3343ccdff337f033
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 743093537
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2da70aac01560000a04ab28076998000acab2ab0002c2acaac00010abc600000559579400000000600a6480001800000cabc6000004e15794
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x594c000120c002800058e000acabd638002c2af58e015756558f4055ce1563d0001578ca040558ed3815594c000ec94ab28000302
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1da70ad5951da769c2157b2af8558cab00018000), (unpackWindows 5 3 5 0xab594c55940028000), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 743093557
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f1fc0c7f33c3c0c400f10ccf3f33000cf00330000c330303ccc0f33c
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33ef00cff03efc008303e0ccf83ccd3f337c0cd3f3c7fcf103337fccd
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 2023101217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f0c7331
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc203370cdf00bcc2
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3303101217
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c0c3000c4331
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff308c3ec0cfc0203370cd3008cc2
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 4583101217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f0c7331
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f8033c0cccc2c334002f00bcc2
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 5863101217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f0c7331
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033c0cfcc2c337c023308c3e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 9703101217
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c0c3030c4331
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc203370cdf00bcc2
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 10983101217
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f0c7331
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc2c334c02f00bcc2
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 12263101217
noncomputable def c85tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7cfffffb02df3c77fec0b7c83fffb02df2efffec0b7cff8efb000000000600a6480001802df20003ec0b7c801ffb0
noncomputable def c85tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b4e28101560000a0400000032810001c738a04b2abbff8f02caa007e3c0b2af1df8f02caa0ffe3c0b2affff8f0
noncomputable def c85tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767456503992) c85tlll c85tllr
noncomputable def c85tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5903f1e55000ae8f2f24002fe3cbc90165c7479556530003e250157fe39c5400039da7152aca01f2e64002f1ced2d
noncomputable def c85tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x165b801fe65000bfff1d74ab2fffc75d016e007f994002bbfc75d0165ffc795400283fc75d2aca0ff1d74ab2bbfc75d
noncomputable def c85tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23953612373) c85tlrl c85tlrr
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 133752597) c85tll c85tlr
noncomputable def c85trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800058e016fffff99565bffffe652aca0000c0805bbbffe65596fc77f99405b83ffe65596e0fff99565bbbffe65
noncomputable def c85trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5903fcabb016fffc65c965300004832de4000183c05b83f1972000ae76a4e965b8003972016fc7465c805bbbf1972
noncomputable def c85trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804841786) c85trll c85trlr
noncomputable def c85trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x165b800cccb2de4effd91cb797fff647016e003332cb7971df6470165fff2aecb797f8e6472de4007d91cb7903ff647
noncomputable def c85trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x165c73abac05bffecccb596fffb332c05bbbecccb596fc73332c05b83ecccb596e0fb332d65bbbecccb
noncomputable def c85trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24681172171) c85trrl c85trrr
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23953656507) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24681250405) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x7fff77fe0fff8ef801ffff8eff01fe39daffe2efc41f8f1d1ff1dc7380018000), (unpackWindows 8 3 5 0x596e02dc05900ab594c55940028000), c85t⟩
theorem c85tlll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlll.values = true := by
  decide +kernel
theorem c85tllr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tllr.values = true := by
  decide +kernel
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767456503992) c85tlll c85tllr (by decide +kernel) c85tlll_closed c85tllr_closed
theorem c85tlrl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlrl.values = true := by
  decide +kernel
theorem c85tlrr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlrr.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23953612373) c85tlrl c85tlrr (by decide +kernel) c85tlrl_closed c85tlrr_closed
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 133752597) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trll.values = true := by
  decide +kernel
theorem c85trlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trlr.values = true := by
  decide +kernel
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804841786) c85trll c85trlr (by decide +kernel) c85trll_closed c85trlr_closed
theorem c85trrl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trrl.values = true := by
  decide +kernel
theorem c85trrr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trrr.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24681172171) c85trrl c85trrr (by decide +kernel) c85trrl_closed c85trrr_closed
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23953656507) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24681250405) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 14823101217
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f0c7331
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ec0cccc203370cdf00bcc2
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 16103101217
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c0c3030c4331
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ec0cccc203370cdf00bcc2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 17383101217
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f0c7331
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ec0cccc2c334c02f00bcc2
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 22503101217
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c0c30f0c4f31
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30fbc3ec0cccc203370cdf00bcc2
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 23783101217
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f0c7331
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ec0cccc203370cdf00bcc2
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 743109237
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf13033c3100c303030c00f1
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc3ec0cc0f33c0bf02f008302cc08c3e
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 743109257
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033703100c0c303033c31
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303ccf02f008302cc0bf02
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 743109277
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc337c3100c0c3030300f1
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cff020c0b3023c08c3e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 743109297
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337c3100c0c3030300f1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 743109337
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd33c40f1c3c7cf1303000cc030c3000c3030f0c3c31
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3fcfb33e3cfb033f0fbf0230fb302f0083023c0833e
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 743109357
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd000800dc0340cdf0c40f100c0c3030330f1
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3e00cf033cc08f02300bc020c0bf02
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 743109377
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b0f103370cd30c7c3100c0c3030300f1
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303cc03ecc08f02fc0b03e
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 743109437
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd33c7cf1c337c3103c7c3000c0c3030f30f1
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cff3eccf8f3ec0ccc3ef0f8f020c0b302fc0833e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 743109457
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337c3100c0c3030f00f1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 743109477
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337c3100c0c3030f00f1
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 743109497
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337c02c337cf10334ccdc3c7c3103c7c3000c0c3030f0cf1
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cf0333cfbf3ef0cfc3e0cfbf02cc08f0230fb33e
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 743109537
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fc03f30fc33f0ff0ffc03f000c0c30cfc0c3c
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd3fc7ff1f037cf10fc70f1f0c40f133c73f1
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e3c0bf0230fbc020c08fcd0f373cdff37302
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3f3f8ffe3cfbf3e33fbffe
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 743109557
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337c3100c0c3030f00f1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 743109577
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdf00b0f130340cd30c7c3100c0c3030f00f1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc0fec3fb03300fb03ecc08f02fc08c3e
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 2023117217
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c303030c0cf0
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc334ff1ffc7c0df3c43f103c70f133c73f1
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefffbc3e33fbcfeff37c020f373cd3f34c3e
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0ffcccc0f0ccf3333ccfc0f
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 3303117217
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc3031f0c7cf000c0c3033c0ff0
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f340cd0fc73f1f0370cd
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffec0ccc3eff34c02f008cfe
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f3ccff33303c30f
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 4583117217
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1f3c0ff000c0c3033c3ff0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bfcd000bc020f373cd03370cd3334fcd
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc33330f80fe0f0b3c200f83fe
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c3ff0f033c30ffccc00fc03f30f
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 16103117217
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc3c3103c7cf000c0c3033c0ff0
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370cdf337c0df3c4ff1ffc40cd
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3fbffec0ccc3e3f37fcdf00bc3e
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f3ccff3330fc33f
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 17383117217
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2ff34c02f00b3cdc337ccd0f34fcd
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c0cc333cccccfe3f0bfc230f8ffe
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33fc0fcc3ff0ff33f
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 22503117217
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4711281fd5a0001434004bb739f0015a0000a040000003281696e000e7c0004ce739f000000000600a6480001800013b76e6e0004ee739f0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b4a01cf977f5f815b755017fb76dd57f5feddb7550000edcf894002cf91c35694c000f8940004e73e250001b9cf89405f815b755
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115193621) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b9f120da5300004830000edb920c0004e7c483000bc8e3f18bfa8e7cfc6fd7e01cebc4ad28000302000a0001a3abfa80036ce
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xafeaedbb7febfaab6edff000aedbb7fcbfabb6edffafea002b6dc002ab6edff015a39f225cad2807cb9b2fea002b6dcbfaab6edff
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119769239) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25719020257) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x73e6ddb02b7c8e1db9ee739ce601ce7c8bb6e56dc00280018000), (unpackWindows 9 3 5 0x7ebf017f5fd4bfa80ad694c56940028000), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115193621) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119769239) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25719020257) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 743133537
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff3c3103c73fc33f3cfc0ff0ffc
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7c3dcfc4ff1ffc40fd
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefff8c3e3ff7ffdf008cfe
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 743173237
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc000cc0333f000c0c300fc0ff0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff33c3103c73cc3333ccc0f30fcc
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f7cfd0ff7c3dcfc4ff1ffc40fd
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfefff7c0230fbcfe
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 743173257
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7fcc0f333cc3f33c31
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f7cfd0ff7c3d3fc7ff1c0f40fd
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfefff7c0230fbcfe
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 743173277
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f300ccc330ccccfc0ff000c0c300fc3ff0
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f0c40f13f33fcc30c70f1
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0200fb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 743173357
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001268ca04002b64f92c000af93e4b005580002810000f934600ab2807589800000000600a6480001800000d934600002d62d92c
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x594c000120c002800058e000ad935638002be4d58e015716c9ed4055c9f27b5000116c9a5400049f2695594c000ea94ab28000302
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22966638229) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1d64f945b21d62f93db27be4d6c9b58b40018000), (unpackWindows 5 3 5 0xab594c55940028000), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22966638229) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 743173377
noncomputable def c116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff303cc3333ccccf30ff0ffc03f000c0c30cfc0c0c
noncomputable def c116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3fc7ff1f0f7cf10fc70f1f0c40f133c73f1
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c116tll c116tlr
noncomputable def c116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f803e3c0bf02c0fbc020c08ffd0ff73fdfff7302
noncomputable def c116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cc0f3c3cfcfe3ffbf3eccf8f3e33fbffe
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tll.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tlr.values = true := by
  decide +kernel
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trl.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trr.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 743173437
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff0f0f03f000c0c30f0c33f0
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7ffc0ff33fc3ff3c31
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff1f0f70fd
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfefff7c0230fbcfe
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 743173457
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3ff033f33f000c0c300fc0ff0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c31cff0ffcfff00f1
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fdffc7c3d03f4cfd
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfefff7c0230fbcfe
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 743173477
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3ff033f33f000c0c300fc0ff0
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c31cff0ffcfff00f1
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff70fdffc7c3d03f7cfd
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfef008c3ef0fbcfe
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 743173537
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3ff033f33f000c0c300fc0ff0
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c31cff0ffcfff00f1
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c120tll c120tlr
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff8cfef008c3ef3f8ffd0ff73fdc3f7ff1f0f40fdf3f7ffd
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 743173557
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3ff033f33f000c0c300fc0ff0
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c31cff0ffcfff00f1
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c121tll c121tlr
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff8cfef008c3ef3f8ffd0ff73fdc3f7ff1f0f40fdf3f7ffd
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 743181217
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3fc7ff1f0f70f10fc7c3100c0c3003c73f1
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03333fbcfe3ffbffdf00b3fdf3f43fd3ff4c3e
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 3303189217
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00803d03f70fdf0c40f100c0c3000c70f1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033003c0cf3f0bfc2c3083c2cf08c3e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 4583189217
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c40fdc3f7c3100c0c3030c40f1
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c03ecf08fc2ff08c3e
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 5863189217
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdf0080f100c0c30f0c70f1
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c0333f0bfc230fb033
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 8423189217
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f4fcfd0c3f4f0fdfc3f4f031003c4f330000c33030fccc3c0fd
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cff333cf3fefcffbc0330c0f803fefc008f3c2fcf0833fe
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 9703189217
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdfcc40f1c3c4331ccc4c3100c0c30f0c4f31
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00fcf08fc2330bcc20f0bfc2
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 16103189217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f40fdc3f40f100c0c30f0c70f1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3fb03303fcc3ecf08fc2ff080fe
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 17383189217
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fffc2cf08fc230fbc0203f70fd03c403030c3c31c3c43c2
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 18663189217
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c2c3f4cfdf3f40f1c3c7c3000c0c30f0c40fd
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330ff3fe3ff8c3e3f0bfc20ffbffe
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 21223189217
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc3c3103c73f000c0c300fc0ff0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7c3dcfc4ff1ffc40fd
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3f0bfc230f83c23ff7ffdf00b3c2
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb033
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 22503189217
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f73f13fc7ff103c70f100c0c30f0c43f1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fccfef3fb0333f0bfc2f0083c2cf08c3e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 743197237
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c4ccc00c0c30c033ccc
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033c3f7c0230f83f3
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 743197257
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f7c3103c70f13333ccc00c0c30f033031
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3300bc0230fbcf3
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 743197277
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0c40f1c3c7ccc00c0c303330c31
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033f00b03e30f83f3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 743197337
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5580002815bf23b36df16fcb6cdb7c7c2766d9bc0ab7d9b6e647c2601d9bc165c8003b7c0156db728f00558edca14000b6e534b0000535418000000000600a6480001800001ca6a850ab28076e64
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5be03b7274d6f836dc9d32aca01ff26cab7db9486a594c000120cab7d9bfcc3000a0001638055f29a7d12aca0000c096f80ecdfcd0001aa0ca056530003fa55be0db37f34002d35458e
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdb7076e729ab36c01dadca53546d9a3b340018000), (unpackWindows 7 3 5 0xb7c0ab780ab594c55940028000), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 743197377
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f133c7cf1f333c3100c0c3033300f1
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0330fcf3f3ccf8f3e30fbc3e0cfbf3e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 743197477
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c7cfc00c0c3033f3c31
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033f008c3ef0f83f3
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1063053237
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0230f8fcd0f373cdff340f1c333c31003003033c3cf003330f1
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1063053257
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0230f8fcd0f373cdff370f1f0c40f1033003033c3cf0c33000d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1063053277
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c40cc00c0cf0f3c30cc
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03e30fbfcd0f373cd3f37c02
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1063053337
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xba0012a55c000140254a55c000ad4ce6abd0000009a94abd0000ad0266abd0000ad9ce6abd0000ad0012abd0015af4ce73cc0015af9ce73cc0015af00133cc00000000000180015a500009c98015af02673cc0000004a94abd0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x59cd4abe8000ad00000281000050254abe8015b44ce73564015b49ce73564000054cd4abe8015b400009564015b400133564000ba4ce6a55c000149cd4a55c000ba0266a55c000ba9ce6a55c015b402673564
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 87188350300) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xad4ce79a3d000ad9ce79a3d000059cd57d350000502557d35000054cd57d35000ad02679a3d000ad0254a7a9000ad4cd4a7a9000009a957a150000052957281000004a957a15000ad00139a15000ad9cd4a7a9
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b5f04ce739ab2b5f09ce739ab2b5f0001339ab2b4a6000004832b5f0000099ab2b5f0026739ab015af9ce6a82a000054a94a6de015af0266a82a000050000068e015af0012a82a015af4ce6a82a000059a94a6de
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23798413787906) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x9ce734ce7302673001339ce6a4ce6a0266a9cd4a4cd4a9a94a4a94a0254a0012a0000900000), (unpackWindows 5 4 5 0x15af000ad015a50000500000), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 3) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 3) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 3) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 87188350300) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 3) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 3) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 3) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23798413787906) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 3) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1063053377
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3fc3ff0c033cf000c303033c03f0
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf10fc40f10f333ccf0c4cf1
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc083023c08c020f34fcdff37c02
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033f0f8cfe3ff80f3
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1063053437
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f130f00fcc3f3cf000f3c3000c0c3033c303c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ec0ccfcdff37c02f3343cd03370cd33373cd
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1063053457
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7c3103c70f1f3c00fc00c303033c30fc
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f008c3ef0f8fcd30343cdcf37fcd
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1063053477
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c3e3f343cdcf37fcd03c70fcf0c7cf000c0cf003f30f1
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1063053537
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c40f10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffec0cfc3ef008c3e33f83cd3f37c0df3c43f1f337fcd
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1063053557
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1f3c00fc00c303033c30fc
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0ccc3ef0f8cfe3f37fcdffc7c0d0f37c02
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1063061217
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1003403100c0cf0f3c3c31
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0230fbfcd0f373cd3f34c02
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1063069217
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff130373f1c3c43f13fc7cf0f0c70f000c00f033c00f1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccfe03fb0fef3fb002f008fcd0f373cdff34c3e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
