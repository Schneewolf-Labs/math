import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c200M : Machine 4 := unpackMachine4 7855869217
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf337cccd0f3370ccd300340ccd33334000d003c700f13ccc000300ccc33330f00c7000d
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfcc30cc0cff030f00c33030c30c33c00f033e30cf8303ec00cb303200cf800c3
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 7855877217
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ad00000a040559f70bf00157bdc2fc00029e0c9d00000000060005580f0ba0000106326e0002ee0c9d0
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5a0a0000e08abe1f70cb12af9bdc32c4002ee17a2d0000c64ca040004193715000a785e8b4abe00f0cb1
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15678338cc05580004032ad0001e05d7ccef7bdc25f32001f7097cc80fbdc25f327def708002c18c5ce
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2af9bdee19cabe00fb8672af87dee19c05a1f7065f001c783193c0076e0c64f016803c197c05a6f7065f
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23066627635) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fbdee07dc00786e0c3c1906300038000), (unpackWindows 5 3 5 0x157c015655a00028000), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23066627635) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 7855917217
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca070f5d64cae02ad00000a070f580ecad800000000600000564c180015603b2a80055d64cae0
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7af07655f25ebb00007c12af07655f24002c99592d7af000020740029d9592d5e1e76564b5787c99592d
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77083265) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156000100d78780ec5d65e1f5931758002800058e7af12655f2568280003825d9e0000e08002d64c58e
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc3d60042d8cabc32b263f7af0cac98ff0f5b2b2c330000cac985f0f58007c330156cacb0cdebb000763f
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735513179671) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737737791433) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x12654ecab2b2ac9803b00038000), (unpackWindows 9 3 5 0x3d782af0f5d9787e1eb015655a00028000), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77083265) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735513179671) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737737791433) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 7855941217
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf7f0f13ccf7c031000c0f330fccc000f1
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033cf003fc00c303e3f3f7fcfdcc0cbf03e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 7855949217
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033cf003fc30cf33ecc0c8303efccf8fcfdf00f43cfdf00c400303ccc3f330003c7fcfd
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 7855997217
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fdf33f7c03df0cf7cf3df00c400f1000c0f33003cc00cf1
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cfcc33cf0fc0cf0fcf8f003cc0c8303e0ccf8f0c3
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 9135853217
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc7331c3c03f000c303003c33f0
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc37ff13037c0d0fc73f1c3c4cf1f3c4ff1
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbff230fbc3e33cbcf23c37f0d30c8ff2
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf033f0cffffbc03f03fccf
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 10415853217
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f130fc7c0f1003c4c0f1f33c40cf0c33c000f0000c30030c03c3c031
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303e0f0f8f3320cccb33320c0fbc30dcc0c8030d30037c00d30c340332
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c33c30cf303cf3f8f0030c30c30fecc3fbc33e00cf8c33ecccf83cfe
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccf0333ccccff333cf30f3033cfcc30f30f3cc33c03fc0cf
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212030) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212030) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 11695845217
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cf030c0f303fc0cc3230f80f100c3031c3c7c03
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 23215845217
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc0ffe3c00fc0ffcc0c8f3f2000c3c031003c4303e
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 237773577
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b47c972cd07d1f25cb341f479972cd0015a65cb341b479972cd0015b25cb3400568006ca06d1e001b3400001972894000000006000004a26180000125ca251f478006cd0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0366cd4002ae59b357d2d25c979000000032810001130ca05f4b19725e4016d25c979005b19725e46d2c0019791f4b00065e46d2c65c9791b4b49725e4
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24427652580) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xada19727c62b6925c9f1a8fa19727ae000b2899a3a8fa00067aea3e925c9eba8fa00003020000b944c0a8fa2e59b3da3e80366cf4ada2e59b3d2b500000c08002800068e
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d1eb92e92df47ae4ba4b015ab94686db4780cba4b7d1e032e92e8fa2e4b95a015a000100c002ae4b95a2b68032e56a8fa00cb95a2b68b92e569f478000a1b
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671922522) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745714588477) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x92e465c9728ae4b019728980030000), (unpackWindows 7 3 5 0x147d0ada3e8f6d1e02b40028000), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24427652580) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671922522) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745714588477) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 237781397
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034cf103c70f1f3c400cc030c3000c3030f0c0031
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03f0f8003c00f002300bccdc334ccd0008c3e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 237781577
noncomputable def c212tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc00330c0cc0f030000c03030cc0c3f030
noncomputable def c212tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c7003c000c7f3300ccc333303ccc0003c
noncomputable def c212tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c212tlll c212tllr
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c34030dc0c34c00d00037000df0034fcf10f3c73cf1333c700f1033c70cf1f33c7fcf1
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3373ccd3f337cccdc3334cccd0f337f0cdcc334f0cdf033400cdc0334c0cd0c3340ccd
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30cf0033c30ff33ecccf8f33ecc00c303ef030bc03ec030bc0020c00800c230308333e
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c212t⟩
theorem c212tlll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlll.values = true := by
  decide +kernel
theorem c212tllr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tllr.values = true := by
  decide +kernel
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c212tlll c212tllr (by decide +kernel) c212tlll_closed c212tllr_closed
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 237781597
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c400dc03703c00c7c3000c0c3000f00f1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00c0c3c30f03e30f8c02f33700200f8c03
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 237813257
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f30fcc033000c0c30f0c3330
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103370f13c33f0c03c4cf1
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c214tll c214tlr
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03fcf8c033c0f33e30fbc3ec30bccdc00b302c0f8f3e
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 237813277
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f30fcc033000c0c30f0c3330
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103370f13c33f0c03c4cf1
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fb03e30f80c2f337002cc0b0c2
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc033cfbf3e300cf03
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 237813297
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c3cc3f300c3033000c0c30f0c3330
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3334cf1fc300f1c3c7cf1
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef0f833eccfb03ecc0b0c200f8c3e
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330ff03300fc033c0c0c3
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 237813337
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fc300f1c3c730c3033c0c0c30f0c
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ecc0b0c2c0fbccd03370cd3337002
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03ccf8f3efcfbc03
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 237813357
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c703130c7f0ccc30f0c00c7c31
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02300bc02cc08ccdf3340cd3037c0dc337002
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cf3efcfbc3ec0f8c3eccf8c03
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 237813377
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f30fcc000cf0c033000c303030c3330
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf13c33f0cf03030ccc300f1
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb302c30803ec008c023337ccd000bc02
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3fcf8c03f0fb33e3cfbc03
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 237813397
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000800f10c3343ccd3f0c0f330000c0f030030c0030c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0cf0030300cfc03f3308303e00c0bc302f03083c3e
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 237813457
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f30fcc033000c0c30f0c3330
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103370f13cf3f3c03c4cf1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c221tll c221tlr
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03fcf8c033c0f33e30fbc3ec30bccdc00b302c0f8f3e
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 237813477
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c3cc3f300cf033000c0c30f0c3330
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc334cf1fcf00f1c3c7cf1
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fb03e30f8cc2c00b302c30bcc2
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc033cfbf3e300cf03
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 237813497
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f30fcc033000c0c30f0c3330
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103370f13cf3f3c03c4cf1
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c223tll c223tlr
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03fcf8c033c0f33e30fbc3ec30bccdc00b302c0f8f3e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 237813557
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f30fcc033000c0c30f0c3330
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103370f13cf3f3c03c4cf1
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c224tll c224tlr
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03fcf8c033c0f33e30fbc3ec30bccdc00b302c0f8f3e
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 237813577
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b05d2f4bc05c9b4bd2f01b059af4bc05c9a6bd2f01705d2f4bc000014bd1e500558006ba00000000060000051e618000006bd1e517059af4bc0
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24d85e97a2d2ae57a5e8d64d800d7a2d000b7a5e8b60b85e97a2d0000f30ca0400280d7a2d6c16001af20055d2f4bc80000000ca060b800d7a2d
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582024387528) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24d81af45de82e14bd177a0b800065de9360001977a0b81af45de000b4799638ab91af46be82e40000c080005e8f302000a0001638ab952f46be
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c9b7a5e14d72680d78535c177a5e14db05de9785301577a3e46d70580d78530156000100d705800091b6c16000246db0580d7853
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2531970205150) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735513150210) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd2e035e97a1af4bd1f47980030000), (unpackWindows 9 3 5 0x1572936105c1726b60b5c1602ac0028000), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582024387528) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2531970205150) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735513150210) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 237813597
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf333303ccc0033c3c0c00330000c03030cc0c03330
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd0c33730cd03334c0cd003c40cf100337c0cd
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf8303e00cf8c33ef0008c03e0f3373ccd3000bc03e
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc30330c3cc3cf30f30c3cc00cf0030c30cf0c3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 237821257
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc3030c3033c0ccc33f300033c3000c0c303cc300c
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df03400d03c70f1c0373313cc7c31c0c4c310cc7f31
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf02fc0bc02c008c02cc0b0cd3337f0dcc34f0d0337ccd
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0f33e3cfb03e330bcc230f8c03
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 237821277
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c33f30ccc0f30f0c0030c0c0c300cc000c
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0dc034c0df3c70f133c400dfcc73313cc7c31c0c4c310cc40f1
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f02cc08f02f00b0023008302f3370cd3337f0dcc34f0d0334002
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0ccc3f00ff3e300cf03ccf8c3ef0fbcc2c308cc2c0f8f3e
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 237821297
noncomputable def c229tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c229tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7f0c00c730c3033c0c0c30f0c
noncomputable def c229tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c229tlll c229tllr
noncomputable def c229tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f31f0c4331ccc7f31
noncomputable def c229tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3730d3c37c0d003700d303430d
noncomputable def c229tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c229tlrl c229tlrr
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c229tll c229tlr
noncomputable def c229trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c02f008002c334ccdf337002
noncomputable def c229trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbcc200fb0c23c0bf020308cc2
noncomputable def c229trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c229trll c229trlr
noncomputable def c229trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cf3ef0f833eccfbf3e
noncomputable def c229trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330ff030c0f3033c0c0c3
noncomputable def c229trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c229trrl c229trrr
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229tlll_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tlll.values = true := by
  decide +kernel
theorem c229tllr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tllr.values = true := by
  decide +kernel
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c229tlll c229tllr (by decide +kernel) c229tlll_closed c229tllr_closed
theorem c229tlrl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tlrl.values = true := by
  decide +kernel
theorem c229tlrr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tlrr.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c229tlrl c229tlrr (by decide +kernel) c229tlrl_closed c229tlrr_closed
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trll_closed : every (GhostNGram.checkLocal c229M c229S 1) c229trll.values = true := by
  decide +kernel
theorem c229trlr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229trlr.values = true := by
  decide +kernel
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c229trll c229trlr (by decide +kernel) c229trll_closed c229trlr_closed
theorem c229trrl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229trrl.values = true := by
  decide +kernel
theorem c229trrr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229trrr.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c229trrl c229trrr (by decide +kernel) c229trrl_closed c229trrr_closed
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 237821337
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c33f0c0c30c0cf03330c0030f30fcc0c3000c3030f0c300c
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034c0df3c70f133c400dfcc73313cc7c31c0c4c310cc40f1
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0bf02f00b002300b30233340cdc334f0d0c3730dfc37ccd
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff033cfbc3eccfb03e330bcc230fbf3e
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 237821377
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x313c33f0c0c30c0cf03330c0030f30fcc0c3000c3030f0c300c
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0034cf1f3c700d03c4f31fcc433130c7c31ccc70f1
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c23c0bf02f00b002300b302f3370cd3337f0dcc34f0d0334002
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff033cfbc3eccfb03ef30803e30fbf3e
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 237821397
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xbc00200c3430cd0f3340c0c030c4fc30000c0f0303ccc000f1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033cc0c3c3e0000cf003f030bccc2f300bc3020cc08303e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 237821457
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0031ccf3c3c0cf0f3cc0f3f3000f3c3000c0c303cc0c3c
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0034cf1f3c700d03c4f31fcc433130c7c31ccc70f1
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0b0c2cc08c02f008f02f3370cd3337f0dcc34f0d0337002
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf03300fc03fc0f33e3cf8c3ef30b03ef0fbf3e
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 237821497
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf033c30f3c3cccf3f3000f3c3000c0c303cc303c
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df03400d03c70f1c0373313cc7c31c0c4c310cc7f31
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf02fc0bc02c008c02cc0b0cd3337f0dcc34f0d0337ccd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0f33e3cfb03e330bcc230f8c03
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 237821557
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0031ccf3c3c0cf0f3cc0f3f3000f3c3000c0c303cc0c3c
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0034cf1f3c700d03c4f31fcc433130c7c31ccc70f1
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0b0c2cc08c02f008f02f3370cd3337f0dcc34f0d0337002
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf03300fc03fc0f33e3cf8c3ef30b03ef0fbf3e
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 237829237
noncomputable def c236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c40cdc3370f13033c0c03c4cf1
noncomputable def c236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c236tll c236tlr
noncomputable def c236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ec30b03e30f8f02c008302cc0bf02
noncomputable def c236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03ccf8f3efcfbc03
noncomputable def c236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c236trl c236trr
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tll_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tll.values = true := by
  decide +kernel
theorem c236tlr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tlr.values = true := by
  decide +kernel
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c236tll c236tlr (by decide +kernel) c236tll_closed c236tlr_closed
theorem c236trl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236trl.values = true := by
  decide +kernel
theorem c236trr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236trr.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c236trl c236trr (by decide +kernel) c236trl_closed c236trr_closed
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 237829257
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c3000cc030c0cf0c0f3000c303030c3f30
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdccc40f100c70310cc70f1
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30fbf02c308cc20c0b302f3370023008f02
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3fcf8c030cfb33e3cfbc03
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 237829277
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cfcc000cc033c3000c303030c0f30
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c334ccdf337cf103c70f133c40cd
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec0f8c3ef0fbf020c0b3023c0b0c2
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc033cfbf3e300cf03
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 237829297
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008ccdf334002f3c40cd03c70f133c70cd
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cf8c3ef0f833e030b0c2cc08f02fc0b03e
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f00c303000f003300f303
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 237829337
noncomputable def c240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cfcc000cc033c3000c303030c0f30
noncomputable def c240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337cf103c70f133c40cd
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c240tll c240tlr
noncomputable def c240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec0f8c3ef0fbf020c0b3023c0b0c2
noncomputable def c240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc033cfbf3e300cf03
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tll.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tlr.values = true := by
  decide +kernel
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240trl.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240trr.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 237829357
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031c030c0cf030f30fcc0c3000c3030f0c000c
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33700d3037c0d33c7cf1f0c40f1c3c400d
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e3c0bf02c30bc020c0b002f334002300b302
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc033c0ff033cfbf3ef0f833eccf8c03
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 237829377
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03000cc030c0cf0c0f3000c303030c3f30
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023337ccd00080cdc3c4cf1f3c70cd
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c242tll c242tlr
noncomputable def c242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f803ec0f8c3e3c0bf02f008302cc0b0c2
noncomputable def c242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03ccf8f3efcfbc03
noncomputable def c242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c242trl c242trr
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242trl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242trl.values = true := by
  decide +kernel
theorem c242trr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242trr.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c242trl c242trr (by decide +kernel) c242trl_closed c242trr_closed
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 237829397
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3303333303f0c033303ccc00c300f0c33030000c030303c0c33c30
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0233008c002cf3340002f00080ccd3333430cd00334c0cdcc3343ccd
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3e0f0f8c03e3330bccc20c0fb33023030bc30200c08c3020cc0bc0c2
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c3ccc0cf303cc30cf003cf00c300330cf80003cc00cfc03
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3300), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 237829437
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc003cc0f3c3000c303030c0f30
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337cf103c70f133c40cd
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec0f8c3ef0fbf020c0b3023c0b0c2
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc033cfbf3e300cf03
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 237829457
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c3cf003cc0f0c3cf0c0f3000c303030c3f30
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdfcc40f130c7c313cc70f1
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30fbf02c30bcc20c0b302f337002f008f02
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3fcf8c030cfb33e3cfbc03
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 237829477
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc003cc0f3c3000c303030c0f30
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c334ccdf337cf103c70f133c40cd
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ec30b03e30f8f02f008302cc0bf02
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03ccf8f3efcfbc03
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 237829497
noncomputable def c247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc003cc0f3c3000c303030c0f30
noncomputable def c247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337cf103c70f133c40cd
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c247tll c247tlr
noncomputable def c247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec0f8c3ef0fbf020c0b3023c0b0c2
noncomputable def c247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc033cfbf3e300cf03
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tll.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tlr.values = true := by
  decide +kernel
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247trl.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247trr.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 237829557
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc003cc0f3c3000c303030c0f30
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337cf103c70f133c40cd
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec0f8c3ef0fbf020c0b3023c0b0c2
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc033cfbf3e300cf03
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 237829597
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330f000f13ccc03330cccc00c3ccf0c00c300f0c33030000c030303c0c0fc30
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30230c08cc023000bc002f3008cccd0f33730cd3033430cd033373ccd
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf8c33e330f8303e030f83c3e000f8ccc2f3308c0c20cc0b3302f0308c03e
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c33cc0c00c3cc30cfc030cc0c3c03cc00cf003cf00f3303
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3300), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1517837217
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f003c4f30fcc00f0f0c033000c303030c3330
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdc0080cdc334ccdcfc4ff133c7cf10fc7ff1
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe300cf3efcf8cfe30fbc3e030b0c2c0fb33e
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30ffc0ccc30c0f3033c0fcc3
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 2797837217
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc3f3003c433000c0c30f0c3330
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30b002cc08ccdf3c40cdc337ccd
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcf8c03f00f33ec0f8c3ef0f8f3e
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fcc33c0ff03330c30f
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 7917837217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c002003c430cd0f334fc30000c0f030030c0f330
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c00cfc033cc0c303ef0c0bc0c2f33083c3e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 10477837217
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc020c3343ccdf0008f330000c0f0303f0c000f1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c00cfc033cc0c303ef0c0bc0c2f33083c3e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 14317837217
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x14b45545275e052d66c00005518000000f00019d458000003d54527516000014b01545275e0000001275149d202d62cd000551552000052c000019d200000000000000c00b58b3400000151800000019d4527480b58b35545545548
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1149d4603d0052d600055181b452d62c05515603514b58b45545580d4000000019d4603d00000500019d60b400001554527582d14b59b455455460000000000000c50100000075149d140452d62c000056035
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 373067320388833664) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x14b000000200c0000006751808030052de5515514a08000020019d452820000084527514a08000014675148b7600000549d4522dd8014b58000674b460052c80000001808000014000000b0e0052d655149d2d18014b78001545282
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x52d62c055148d7714b58b45545235dc00052c055181e5b00014b455460796c52d62c000018d770052d65515606cbc00052c019d4564b0000000067583c5c000001149d60f170052d60005606cbc00052d149d4564b
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 79273920515) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5829152252125293) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x55149d00019d45545501545500001549d45219d452455452015452452751006751551551000551000006000000), (unpackWindows 5 4 6 0x52d614b58b00014b000005000000), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 3) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 3) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 3) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 373067320388833664) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 3) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 3) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 3) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 79273920515) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 3) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5829152252125293) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 15597837217
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc3f3003c433000c0c30f0c3330
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30b002cc08ccdf3c40cdc337ccd
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcf8c03f00f33ec0f8c3ef0f8f3e
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcc33c0ff03330c33f
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
