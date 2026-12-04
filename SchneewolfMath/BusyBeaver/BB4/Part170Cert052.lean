import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3621M : Machine 4 := unpackMachine4 12687365297
noncomputable def c3621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380330338c0e3c38cce33c83f103c83cc00c03f003c4ff2
noncomputable def c3621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c30fcc3f0cf003f0f3cfcf33330cc3333ccf00f
noncomputable def c3621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3621tl c3621tr
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3621t⟩
theorem c3621tl_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621tl.values = true := by
  decide +kernel
theorem c3621tr_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621tr.values = true := by
  decide +kernel
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3621tl c3621tr (by decide +kernel) c3621tl_closed c3621tr_closed
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 15247365297
noncomputable def c3622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec0cc0f100c0c0c0f30cf2
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3622t⟩
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622t.values = true := by
  decide +kernel
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
noncomputable def c3623M : Machine 4 := unpackMachine4 17807365297
noncomputable def c3623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff303b03303c40300f30cf2
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3623t⟩
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 1) c3623t.values = true := by
  decide +kernel
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 19087365297
noncomputable def c3624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338cf230380f100c03cccf330f1
noncomputable def c3624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30ffc33333b03330cc03f
noncomputable def c3624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c3624tl c3624tr
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3624t⟩
theorem c3624tl_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624tl.values = true := by
  decide +kernel
theorem c3624tr_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624tr.values = true := by
  decide +kernel
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c3624tl c3624tr (by decide +kernel) c3624tl_closed c3624tr_closed
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 22927365297
noncomputable def c3625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1ff300f100c03cc3f30cf1
noncomputable def c3625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcccef3c8c0ef03bcce
noncomputable def c3625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3625tl c3625tr
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3625t⟩
theorem c3625tl_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625tl.values = true := by
  decide +kernel
theorem c3625tr_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625tr.values = true := by
  decide +kernel
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3625tl c3625tr (by decide +kernel) c3625tl_closed c3625tr_closed
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 24207365297
noncomputable def c3626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00f303f1
noncomputable def c3626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3338fcec0cc0ff
noncomputable def c3626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3626tl c3626tr
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3626t⟩
theorem c3626tl_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tl.values = true := by
  decide +kernel
theorem c3626tr_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tr.values = true := by
  decide +kernel
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3626tl c3626tr (by decide +kernel) c3626tl_closed c3626tr_closed
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 25487365297
noncomputable def c3627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf383f23038cce03c43f100c03f00f30cf2
noncomputable def c3627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c3627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3627tl c3627tr
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3627t⟩
theorem c3627tl_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627tl.values = true := by
  decide +kernel
theorem c3627tr_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627tr.values = true := by
  decide +kernel
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3627tl c3627tr (by decide +kernel) c3627tl_closed c3627tr_closed
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 1167365337
noncomputable def c3628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccccf23fc83cc00c033003c4c0e
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3628t⟩
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628t.values = true := by
  decide +kernel
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 1167365357
noncomputable def c3629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccff230380f100c03cc0cc4cf2
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3629t⟩
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629t.values = true := by
  decide +kernel
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 5007365377
noncomputable def c3630tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad54001f72005526eddc854a0001f780b550007dc8000000006000005dc7180000004ddc525550007dc8
noncomputable def c3630tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaa40000e08002ddbbaa9aaa403eeb0655a80fbaa9016a03eeaa552a80fbaa92d6a03eeaa6b5a80fbaa9
noncomputable def c3630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59650689) c3630tll c3630tlr
noncomputable def c3630trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6a001d5baaa9000985e54aa001d5b80028009baa00009bb8e08002800050e000b771d438aa901376ba
noncomputable def c3630trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d5404de4dc05526ee91f54a0000309e555000091fad6a001d5b805aa6ed56e0154000120eb55000091f
noncomputable def c3630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566914078062) c3630trl c3630trr
noncomputable def c3630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2545841865602) c3630tl c3630tr
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4dd37726ed0013771c0038000), (unpackWindows 13 3 5 0x56b5956a5ad552a80b5aaa4a942b554aaa2d5402a80028000), c3630t⟩
theorem c3630tll_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tll.values = true := by
  decide +kernel
theorem c3630tlr_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tlr.values = true := by
  decide +kernel
theorem c3630tl_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59650689) c3630tll c3630tlr (by decide +kernel) c3630tll_closed c3630tlr_closed
theorem c3630trl_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630trl.values = true := by
  decide +kernel
theorem c3630trr_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630trr.values = true := by
  decide +kernel
theorem c3630tr_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566914078062) c3630trl c3630trr (by decide +kernel) c3630trl_closed c3630trr_closed
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2545841865602) c3630tl c3630tr (by decide +kernel) c3630tl_closed c3630tr_closed
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 10127365377
noncomputable def c3631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c83320fc7c32fcc8f313f30c31333003003c03f00f300f1
noncomputable def c3631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33f3f3c3cc3f3c03f3333f3b0333c3bff2303830e33380f3
noncomputable def c3631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3631tl c3631tr
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3631t⟩
theorem c3631tl_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631tl.values = true := by
  decide +kernel
theorem c3631tr_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631tr.values = true := by
  decide +kernel
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3631tl c3631tr (by decide +kernel) c3631tl_closed c3631tr_closed
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 11407365377
noncomputable def c3632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc8c320cc8f320f300f100c00f003303f1
noncomputable def c3632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333c38cce3f3b0f3
noncomputable def c3632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3632tl c3632tr
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3632t⟩
theorem c3632tl_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632tl.values = true := by
  decide +kernel
theorem c3632tr_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632tr.values = true := by
  decide +kernel
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3632tl c3632tr (by decide +kernel) c3632tl_closed c3632tr_closed
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 12687365377
noncomputable def c3633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338cce3038cf23fc8f0e0cc80f10fc43f000c00f00f300f2
noncomputable def c3633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c3633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3633tl c3633tr
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3633t⟩
theorem c3633tl_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633tl.values = true := by
  decide +kernel
theorem c3633tr_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633tr.values = true := by
  decide +kernel
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3633tl c3633tr (by decide +kernel) c3633tl_closed c3633tr_closed
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 17807365377
noncomputable def c3634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333203ccb3032003c403f100cc803cc30f30c0cc000c00cf003330cfcc
noncomputable def c3634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfccf3f0f338c033300ff3ff20c03b3cf20c3cb30f2ccfc830ce
noncomputable def c3634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c3634tl c3634tr
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3634t⟩
theorem c3634tl_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634tl.values = true := by
  decide +kernel
theorem c3634tr_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634tr.values = true := by
  decide +kernel
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c3634tl c3634tr (by decide +kernel) c3634tl_closed c3634tr_closed
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 19087365377
noncomputable def c3635tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b1b0009b568dac0026d58055266db46000b371d43800280099aab5620026d5800038e3281000099b8e080000133714000000006000004dc71800000000ca04002800050e
noncomputable def c3635tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa204cdaed56a80098cf8dac0002a9ed6b0000aa72aac04ceadc055266e89fb5620002a9e36a80004830154000120eb1a8000483b5aa000120eb1b0000aa7
noncomputable def c3635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099086678) c3635tl c3635tr
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1334cdc00266e38000), (unpackWindows 9 3 5 0x5ad68dad58d8aab2ad5b56202a80028000), c3635t⟩
theorem c3635tl_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635tl.values = true := by
  decide +kernel
theorem c3635tr_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635tr.values = true := by
  decide +kernel
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099086678) c3635tl c3635tr (by decide +kernel) c3635tl_closed c3635tr_closed
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 22927365377
noncomputable def c3636tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1ff300f133c43cc00c00f00fc0fcc
noncomputable def c3636tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf23fc7ff10ccbcf2
noncomputable def c3636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3636tll c3636tlr
noncomputable def c3636trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f338fceff3bf0ef03830e3c38cce
noncomputable def c3636trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f303cf0f30fcf03f
noncomputable def c3636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c3636trl c3636trr
noncomputable def c3636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3636tl c3636tr
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3636t⟩
theorem c3636tll_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tll.values = true := by
  decide +kernel
theorem c3636tlr_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tlr.values = true := by
  decide +kernel
theorem c3636tl_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3636tll c3636tlr (by decide +kernel) c3636tll_closed c3636tlr_closed
theorem c3636trl_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636trl.values = true := by
  decide +kernel
theorem c3636trr_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636trr.values = true := by
  decide +kernel
theorem c3636tr_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c3636trl c3636trr (by decide +kernel) c3636trl_closed c3636trr_closed
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3636tl c3636tr (by decide +kernel) c3636tl_closed c3636tr_closed
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 24207365377
noncomputable def c3637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38cf23fc8c0e03c43f100c00f00f30332
noncomputable def c3637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f3b033cccf3f3
noncomputable def c3637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3637tl c3637tr
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3637t⟩
theorem c3637tl_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637tl.values = true := by
  decide +kernel
theorem c3637tr_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637tr.values = true := by
  decide +kernel
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3637tl c3637tr (by decide +kernel) c3637tl_closed c3637tr_closed
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 25487365377
noncomputable def c3638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383ce30383f23fc8f0e0cc80f10fc43f000c00f00f30cf2
noncomputable def c3638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3c0cf33333ccff3
noncomputable def c3638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3638tl c3638tr
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3638t⟩
theorem c3638tl_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638tl.values = true := by
  decide +kernel
theorem c3638tr_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638tr.values = true := by
  decide +kernel
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3638tl c3638tr (by decide +kernel) c3638tl_closed c3638tr_closed
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 2447365397
noncomputable def c3639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c800f103fc430f2c30330f0c000c003f0c003003cc
noncomputable def c3639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf03ccccf333033cc0330c0383c0e0cf38cc33
noncomputable def c3639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c3639tl c3639tr
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3639t⟩
theorem c3639tl_closed : every (GhostNGram.checkLocal c3639M c3639S 2) c3639tl.values = true := by
  decide +kernel
theorem c3639tr_closed : every (GhostNGram.checkLocal c3639M c3639S 2) c3639tr.values = true := by
  decide +kernel
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 2) c3639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c3639tl c3639tr (by decide +kernel) c3639tl_closed c3639tr_closed
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 5007365397
noncomputable def c3640tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2a6b99a90000000ca0400024e328184d556d730005555b5cc02cd556d730273555b5cc09cd404d7300b350135cc084d404d73000000135714000000006000003927180015404d730150b0135cc0
noncomputable def c3640tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b92750e00015724e08002800050e2aa09ae6766139b6b99a99ce6dae66a66a826b99d95426dae66a4002b6b99a90166dae66a6139a6b99a954269ae66a4b39a6b99a99ce69ae66a4b39b6b99a9
noncomputable def c3640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24065579433) c3640tll c3640tlr
noncomputable def c3640trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x59d5b556684e604d559a7398135566542604d559a6a826adada016604d5598b39813556685a00026b68aa80009ada9aa00026b680028009aaa85a00002c98aa826aeb269aa004d6cd8aa826adada
noncomputable def c3640trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cd49ab615e73526ad8579cd4002615cb35000985784d4002615d50b00098570155572607ed0b000048300009ab920c055000048384e756d559a739d5b5566542c000120d50b01356bb
noncomputable def c3640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771439154534) c3640trl c3640trr
noncomputable def c3640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656437275430) c3640tl c3640tr
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab6a04d535726adab920025c938000), (unpackWindows 15 3 5 0xa85a739c2732ce6a84c059c2d09aa05542735426a2cd402a80028000), c3640t⟩
theorem c3640tll_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640tll.values = true := by
  decide +kernel
theorem c3640tlr_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640tlr.values = true := by
  decide +kernel
theorem c3640tl_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24065579433) c3640tll c3640tlr (by decide +kernel) c3640tll_closed c3640tlr_closed
theorem c3640trl_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640trl.values = true := by
  decide +kernel
theorem c3640trr_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640trr.values = true := by
  decide +kernel
theorem c3640tr_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771439154534) c3640trl c3640trr (by decide +kernel) c3640trl_closed c3640trr_closed
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656437275430) c3640tl c3640tr (by decide +kernel) c3640tl_closed c3640tr_closed
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 6287365397
noncomputable def c3641tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x150b013dcc09cd404f7303735013dcc086d404f7300055013dcc0000000006000003927180000004d5c50b35013dcc0
noncomputable def c3641tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1669ee66a400024e3281000a9ee66a61b555bdcc02cd556f730273555bdcc0dcd556f73000000003281
noncomputable def c3641tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906920128) c3641tlll c3641tllr
noncomputable def c3641tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3739b7b99a90166dee66a4b39b7b99a99ce6dee66a550da7b99a99ce69ee66a7739a7b99a986e69ee66a4002b7b99a9
noncomputable def c3641tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0026aa8002800050e000ae49d43b6a827b9dd95436dee66a4aa827b9dd99aa09ee776400055c9382
noncomputable def c3641tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317595941289) c3641tlrl c3641tlrr
noncomputable def c3641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771390937513) c3641tll c3641tlr
noncomputable def c3641trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2739813d566daa09ab7b68059813d5662ce604f5598aa826adeda9aa00027b6b6a80009eda85a00027b6a6a826adeda
noncomputable def c3641trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x154000120f739d5bd56686e756f5598b39d5bd56686e604f559950d813d566016756f559a739d5bd566
noncomputable def c3641trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3795007559014) c3641trll c3641trlr
noncomputable def c3641trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa004d6cde1680000b272aa09abac9e6a80000b27b42c000120c00026ae4830155572607f6a80000b27
noncomputable def c3641trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdcd49ab61dcb3526ad8779cd49ab61df7350009877542c002615cb3500098779cd400261de1b50009877
noncomputable def c3641trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1446063068859) c3641trrl c3641trrr
noncomputable def c3641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1446061802627) c3641trl c3641trr
noncomputable def c3641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732291964634) c3641tl c3641tr
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55bd027a04d535726adab920025c938000), (unpackWindows 18 3 5 0x150daa1686e7b9ce739967301670b436a84d502aa10dab7354e6a2cd402a80028000), c3641t⟩
theorem c3641tlll_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tlll.values = true := by
  decide +kernel
theorem c3641tllr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tllr.values = true := by
  decide +kernel
theorem c3641tll_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906920128) c3641tlll c3641tllr (by decide +kernel) c3641tlll_closed c3641tllr_closed
theorem c3641tlrl_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tlrl.values = true := by
  decide +kernel
theorem c3641tlrr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tlrr.values = true := by
  decide +kernel
theorem c3641tlr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317595941289) c3641tlrl c3641tlrr (by decide +kernel) c3641tlrl_closed c3641tlrr_closed
theorem c3641tl_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771390937513) c3641tll c3641tlr (by decide +kernel) c3641tll_closed c3641tlr_closed
theorem c3641trll_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641trll.values = true := by
  decide +kernel
theorem c3641trlr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641trlr.values = true := by
  decide +kernel
theorem c3641trl_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3795007559014) c3641trll c3641trlr (by decide +kernel) c3641trll_closed c3641trlr_closed
theorem c3641trrl_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641trrl.values = true := by
  decide +kernel
theorem c3641trrr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641trrr.values = true := by
  decide +kernel
theorem c3641trr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1446063068859) c3641trrl c3641trrr (by decide +kernel) c3641trrl_closed c3641trrr_closed
theorem c3641tr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1446061802627) c3641trl c3641trr (by decide +kernel) c3641trl_closed c3641trr_closed
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732291964634) c3641tl c3641tr (by decide +kernel) c3641tl_closed c3641tr_closed
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 10127365397
noncomputable def c3642tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4fcc00c4ccc00c03f003303cc
noncomputable def c3642tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbf3203cbc3203c43f130c8f32
noncomputable def c3642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c3642tll c3642tlr
noncomputable def c3642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33f00fc3cf3f30c3c3333f3b0333c38ff2ffc8c0e333b333
noncomputable def c3642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3642tl c3642tr
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3642t⟩
theorem c3642tll_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tll.values = true := by
  decide +kernel
theorem c3642tlr_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tlr.values = true := by
  decide +kernel
theorem c3642tl_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c3642tll c3642tlr (by decide +kernel) c3642tll_closed c3642tlr_closed
theorem c3642tr_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tr.values = true := by
  decide +kernel
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3642tl c3642tr (by decide +kernel) c3642tl_closed c3642tr_closed
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 11407365397
noncomputable def c3643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c0e3cc80f233c80f10fc40cc00c03f00f30c32
noncomputable def c3643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f0ccf3333338fcec0cf0f3
noncomputable def c3643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3643tl c3643tr
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3643t⟩
theorem c3643tl_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tl.values = true := by
  decide +kernel
theorem c3643tr_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tr.values = true := by
  decide +kernel
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3643tl c3643tr (by decide +kernel) c3643tl_closed c3643tr_closed
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 12687365397
noncomputable def c3644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce3f38f0e3fc8c0e03383f103c83cc00c03f003c4cf2
noncomputable def c3644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3cc333c0ccc33cccf3f3
noncomputable def c3644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3644tl c3644tr
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3644t⟩
theorem c3644tl_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tl.values = true := by
  decide +kernel
theorem c3644tr_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tr.values = true := by
  decide +kernel
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3644tl c3644tr (by decide +kernel) c3644tl_closed c3644tr_closed
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 17807365397
noncomputable def c3645tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x17f66458002c12750e000bec9d43800037d93820001938ca040005e09382000a00014380000003281015577dfd500093eedf74000004de05000000001800001049c6000007b271800154d7dfd5000024e3281
noncomputable def c3645tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x155d3eed7fb000176fb32c0093efeee7000afbfb2ac0555e09a9f0154df66a7d55d01377c30154000120c12eb5f76fa04bb77ddbe8aaaddafbea000a0026ea8aaaddbed662aaa9bbefa800026f0483
noncomputable def c3645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733003844902) c3645tl c3645tr
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xfbfaedf37d9bbeed7dc09ba6f04ddf76bdf76de090013ec9e0938000), (unpackWindows 5 3 5 0x1555002402a80028000), c3645t⟩
theorem c3645tl_closed : every (GhostNGram.checkLocal c3645M c3645S 2) c3645tl.values = true := by
  decide +kernel
theorem c3645tr_closed : every (GhostNGram.checkLocal c3645M c3645S 2) c3645tr.values = true := by
  decide +kernel
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 2) c3645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733003844902) c3645tl c3645tr (by decide +kernel) c3645tl_closed c3645tr_closed
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 19087365397
noncomputable def c3646tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8dac0026d5ad6b0009b56546c0026d5800280099aab5620026d5ab1b0009b56000a000143800024e328100013724e0800001337140000000060000039271800000000ca04002b92750e
noncomputable def c3646tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x546a04cdaee36a80098cf2aa299baa9e36b0000aa7b5ac0002a9d51b0133ab7b5620002a9c000266e4830155372627e36a80004830154000120eb1a8000483b5aa000120eb1b0000aa7
noncomputable def c3646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732466436950) c3646tl c3646tr
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99a66e9b920025c938000), (unpackWindows 10 3 5 0x2d6b46d6ac6ca8da36adab12aa202a80028000), c3646t⟩
theorem c3646tl_closed : every (GhostNGram.checkLocal c3646M c3646S 2) c3646tl.values = true := by
  decide +kernel
theorem c3646tr_closed : every (GhostNGram.checkLocal c3646M c3646S 2) c3646tr.values = true := by
  decide +kernel
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 2) c3646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732466436950) c3646tl c3646tr (by decide +kernel) c3646tl_closed c3646tr_closed
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 24207365397
noncomputable def c3647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38cf23fc8c0e03c43f100c03f00f300f2
noncomputable def c3647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f33f3b0330ccf3f3
noncomputable def c3647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3647tl c3647tr
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3647t⟩
theorem c3647tl_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647tl.values = true := by
  decide +kernel
theorem c3647tr_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647tr.values = true := by
  decide +kernel
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3647tl c3647tr (by decide +kernel) c3647tl_closed c3647tr_closed
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 25487365397
noncomputable def c3648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38fce3c38ff23038cce33c83f103c83cc00c03f003c43f2
noncomputable def c3648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f30ccf33333ccff3
noncomputable def c3648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3648tl c3648tr
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3648t⟩
theorem c3648tl_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648tl.values = true := by
  decide +kernel
theorem c3648tr_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648tr.values = true := by
  decide +kernel
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3648tl c3648tr (by decide +kernel) c3648tl_closed c3648tr_closed
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 1167373437
noncomputable def c3649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fc00f303c00c0c30f0c3c3c
noncomputable def c3649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3c8c0ec334ccd03c70f10337ccd
noncomputable def c3649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3649tl c3649tr
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3649t⟩
theorem c3649tl_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649tl.values = true := by
  decide +kernel
theorem c3649tr_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649tr.values = true := by
  decide +kernel
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3649tl c3649tr (by decide +kernel) c3649tl_closed c3649tr_closed
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 1167381437
noncomputable def c3650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c3650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0ccc3233cbcf2c034ccd00c40f1c3c7ccd
noncomputable def c3650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3650tl c3650tr
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3650t⟩
theorem c3650tl_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tl.values = true := by
  decide +kernel
theorem c3650tr_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tr.values = true := by
  decide +kernel
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3650tl c3650tr (by decide +kernel) c3650tl_closed c3650tr_closed
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 1167413437
noncomputable def c3651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff3f3c0cf0f3c33f3ff0f3c0ff0fcc0030f0c033033c3c3c
noncomputable def c3651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0effc8c0ec0cfcf2ff34cf20f340f13337ccd3f34ff2
noncomputable def c3651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3651tl c3651tr
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3651t⟩
theorem c3651tl_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651tl.values = true := by
  decide +kernel
theorem c3651tr_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651tr.values = true := by
  decide +kernel
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3651tl c3651tr (by decide +kernel) c3651tl_closed c3651tr_closed
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 1167421437
noncomputable def c3652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c3652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c40f10034ffc33f3cfc0ff3ffc
noncomputable def c3652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3652tll c3652tlr
noncomputable def c3652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf323f37fcd30c8ccd0c34f0dfc37ccd
noncomputable def c3652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccc0ef3c8ff2ffc8f0e
noncomputable def c3652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3652trl c3652trr
noncomputable def c3652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3652tl c3652tr
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3652t⟩
theorem c3652tll_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652tll.values = true := by
  decide +kernel
theorem c3652tlr_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652tlr.values = true := by
  decide +kernel
theorem c3652tl_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3652tll c3652tlr (by decide +kernel) c3652tll_closed c3652tlr_closed
theorem c3652trl_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652trl.values = true := by
  decide +kernel
theorem c3652trr_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652trr.values = true := by
  decide +kernel
theorem c3652tr_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3652trl c3652trr (by decide +kernel) c3652trl_closed c3652trr_closed
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3652tl c3652tr (by decide +kernel) c3652tl_closed c3652tr_closed
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 1167429437
noncomputable def c3653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffcfc3f030fc3c3f0f03c000c3f030fc0f003fc
noncomputable def c3653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3fcc38330e3cc38c033fcfc833f23cfcbf0cd003c4f0cd0c3c8300e
noncomputable def c3653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c3653tl c3653tr
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3653t⟩
theorem c3653tl_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tl.values = true := by
  decide +kernel
theorem c3653tr_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tr.values = true := by
  decide +kernel
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c3653tl c3653tr (by decide +kernel) c3653tl_closed c3653tr_closed
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 1167453437
noncomputable def c3654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c8c0ef3f40f133f4cf23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3654t⟩
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654t.values = true := by
  decide +kernel
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 1167461437
noncomputable def c3655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2303bc32f0f4cfdf3f4cf2
noncomputable def c3655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3655tl c3655tr
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3655t⟩
theorem c3655tl_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tl.values = true := by
  decide +kernel
theorem c3655tr_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tr.values = true := by
  decide +kernel
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3655tl c3655tr (by decide +kernel) c3655tl_closed c3655tr_closed
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 1167469437
noncomputable def c3656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef038cf233f7cfdf3cbffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3656t⟩
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656t.values = true := by
  decide +kernel
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 1167493437
noncomputable def c3657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c8c0ef3f40f133f4cf23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3657t⟩
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657t.values = true := by
  decide +kernel
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 1167373457
noncomputable def c3658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3103c73fc3ff3ffc33f3cfc00c3030c0f03fc
noncomputable def c3658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cccf2f3c8c0e3337ccd33c7cf1f037c32
noncomputable def c3658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3658tl c3658tr
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3658t⟩
theorem c3658tl_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658tl.values = true := by
  decide +kernel
theorem c3658tr_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658tr.values = true := by
  decide +kernel
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3658tl c3658tr (by decide +kernel) c3658tl_closed c3658tr_closed
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
noncomputable def c3659M : Machine 4 := unpackMachine4 1167381457
noncomputable def c3659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccf23038ccdc034c0d30c80f100c70310ff003003f30fccff30f1
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3659t⟩
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 1) c3659t.values = true := by
  decide +kernel
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 1167413457
noncomputable def c3660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3f3c00c033c3cf03fc
noncomputable def c3660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf2f3c4ccdf337cf2
noncomputable def c3660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3660tl c3660tr
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3660t⟩
theorem c3660tl_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660tl.values = true := by
  decide +kernel
theorem c3660tr_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660tr.values = true := by
  decide +kernel
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3660tl c3660tr (by decide +kernel) c3660tl_closed c3660tr_closed
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 1167421457
noncomputable def c3661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d0c34f0d00c40f100c00fc0ff000d
noncomputable def c3661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33fc8c0e30c8f3233c8f0e
noncomputable def c3661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3661tl c3661tr
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3661t⟩
theorem c3661tl_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tl.values = true := by
  decide +kernel
theorem c3661tr_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tr.values = true := by
  decide +kernel
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3661tl c3661tr (by decide +kernel) c3661tl_closed c3661tr_closed
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 1167453457
noncomputable def c3662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2303bc32f0f4cfdf3f4cf2
noncomputable def c3662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3662tl c3662tr
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3662t⟩
theorem c3662tl_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662tl.values = true := by
  decide +kernel
theorem c3662tr_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662tr.values = true := by
  decide +kernel
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3662tl c3662tr (by decide +kernel) c3662tl_closed c3662tr_closed
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 1167461457
noncomputable def c3663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2303bc3233f7cfd33c80f1fff3c310ff003033f3cfc3ff3c3d
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3663t⟩
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663t.values = true := by
  decide +kernel
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 1167469457
noncomputable def c3664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b03333cbcf230380f133f4ffc00c03fcfff3cfd
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3664t⟩
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664t.values = true := by
  decide +kernel
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 1167493457
noncomputable def c3665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303333c8c0e03c40300ff0cfd
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3665t⟩
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665t.values = true := by
  decide +kernel
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 2447365477
noncomputable def c3666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e333b03303c70f100c03fccff0cf2
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3666t⟩
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666t.values = true := by
  decide +kernel
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 3727365477
noncomputable def c3667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f3038c3233c8cce03c73fc00c70fc00c00fc0ff30f1
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3667t⟩
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667t.values = true := by
  decide +kernel
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 5007365477
noncomputable def c3668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc03c70f10ff33fc00c00f0c3c0ffc
noncomputable def c3668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b03333cbcf23fc7ff100c8c0e
noncomputable def c3668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3668tl c3668tr
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3668t⟩
theorem c3668tl_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tl.values = true := by
  decide +kernel
theorem c3668tr_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tr.values = true := by
  decide +kernel
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3668tl c3668tr (by decide +kernel) c3668tl_closed c3668tr_closed
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 10127365477
noncomputable def c3669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff0c31f0c43fc00c0cfcf3f0ffc
noncomputable def c3669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0cfc0e33cbcf23038cce
noncomputable def c3669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3669tl c3669tr
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3669t⟩
theorem c3669tl_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669tl.values = true := by
  decide +kernel
theorem c3669tr_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669tr.values = true := by
  decide +kernel
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3669tl c3669tr (by decide +kernel) c3669tl_closed c3669tr_closed
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 11407365477
noncomputable def c3670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e333b03303c4c3200c00fc0ff0cf2
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3670t⟩
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670t.values = true := by
  decide +kernel
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 12687365477
noncomputable def c3671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce3f38f0e3fc8c0e03383f103c83fc00c03f003c4cf2
noncomputable def c3671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3f0f3cfcf333c0ccc333ccc00f
noncomputable def c3671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3671tl c3671tr
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3671t⟩
theorem c3671tl_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671tl.values = true := by
  decide +kernel
theorem c3671tr_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671tr.values = true := by
  decide +kernel
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3671tl c3671tr (by decide +kernel) c3671tl_closed c3671tr_closed
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 16527365477
noncomputable def c3672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffc30c43fc00c0cfcf3f33fc
noncomputable def c3672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0ccc0ef0c8cf2f3cbc0e
noncomputable def c3672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3672tl c3672tr
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3672t⟩
theorem c3672tl_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672tl.values = true := by
  decide +kernel
theorem c3672tr_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672tr.values = true := by
  decide +kernel
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3672tl c3672tr (by decide +kernel) c3672tl_closed c3672tr_closed
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 17807365477
noncomputable def c3673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc0e30c8cf2333b3fc03c70fc00c00fc0ff30f1
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3673t⟩
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673t.values = true := by
  decide +kernel
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 19087365477
noncomputable def c3674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc0cf0ce3338c33303b0f133cb3fc00c03fc03c40ce
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3674t⟩
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 1) c3674t.values = true := by
  decide +kernel
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 22927365477
noncomputable def c3675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff33b033f03bcf23038ccef3c40f133c4ffc00c03fcfff0cf2
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3675t⟩
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675t.values = true := by
  decide +kernel
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 24207365477
noncomputable def c3676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccec0cccf200c03fc03c4c0e
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3676t⟩
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  decide +kernel
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 25487365477
noncomputable def c3677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf383f23038cce03c43f100c03f00ff0cf2
noncomputable def c3677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c3677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3677tl c3677tr
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3677t⟩
theorem c3677tl_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677tl.values = true := by
  decide +kernel
theorem c3677tr_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677tr.values = true := by
  decide +kernel
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3677tl c3677tr (by decide +kernel) c3677tl_closed c3677tr_closed
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 2447365497
noncomputable def c3678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccfc0cc0cec338c3333c80f1c3c43fc00c303ccff0c0e
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3678t⟩
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  decide +kernel
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
noncomputable def c3679M : Machine 4 := unpackMachine4 8847365497
noncomputable def c3679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf38ff23038f0e0ff00f100c03300cf0cf2
noncomputable def c3679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3f3f3cccf0f333ccff3
noncomputable def c3679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3679tl c3679tr
noncomputable def c3679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3679t⟩
theorem c3679tl_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679tl.values = true := by
  decide +kernel
theorem c3679tr_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679tr.values = true := by
  decide +kernel
theorem c3679t_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3679tl c3679tr (by decide +kernel) c3679tl_closed c3679tr_closed
noncomputable def c3679 : VerifiedNonhalting4 := ⟨c3679M,
  GhostNGram.check_neverHalts c3679M c3679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3679t_closed)⟩
noncomputable def c3680M : Machine 4 := unpackMachine4 11407365497
noncomputable def c3680tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc83f130c83fc00c03f003f00f1
noncomputable def c3680tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333830e3c3800e33c83f23fc8c0e
noncomputable def c3680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3680tll c3680tlr
noncomputable def c3680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccfcf3cf0f303f30fc33f3f3c3cc3f3cccc033c0cc33303cf00f
noncomputable def c3680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3680tl c3680tr
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3680t⟩
theorem c3680tll_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tll.values = true := by
  decide +kernel
theorem c3680tlr_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tlr.values = true := by
  decide +kernel
theorem c3680tl_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3680tll c3680tlr (by decide +kernel) c3680tll_closed c3680tlr_closed
theorem c3680tr_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tr.values = true := by
  decide +kernel
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3680tl c3680tr (by decide +kernel) c3680tl_closed c3680tr_closed
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 12687365497
noncomputable def c3681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380330338c0e3c38cce33c83f103c83fc00c03f003c4ff2
noncomputable def c3681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3f0cf0c3f30f333f3f3003cf3330cf333c3cf00f
noncomputable def c3681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3681tl c3681tr
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3681t⟩
theorem c3681tl_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tl.values = true := by
  decide +kernel
theorem c3681tr_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tr.values = true := by
  decide +kernel
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3681tl c3681tr (by decide +kernel) c3681tl_closed c3681tr_closed
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 17807365497
noncomputable def c3682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff303bc0ec0cc0f133c8ffc00c03fcfff3cf2
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3682t⟩
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682t.values = true := by
  decide +kernel
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 19087365497
noncomputable def c3683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e033b0f133cbcf23ff3ffc00c03fccff00f1
noncomputable def c3683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03ff0fccff30cfc33333bccec0cc03f
noncomputable def c3683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c3683tl c3683tr
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3683t⟩
theorem c3683tl_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tl.values = true := by
  decide +kernel
theorem c3683tr_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tr.values = true := by
  decide +kernel
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c3683tl c3683tr (by decide +kernel) c3683tl_closed c3683tr_closed
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 21647365497
noncomputable def c3684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff303b03303c40300ff0cf2
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3684t⟩
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684t.values = true := by
  decide +kernel
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 24207365497
noncomputable def c3685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33383f23fc8c0e03c43f100c03f00ff0cf2
noncomputable def c3685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff3f3b033c0ff0ff
noncomputable def c3685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3685tl c3685tr
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3685t⟩
theorem c3685tl_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685tl.values = true := by
  decide +kernel
theorem c3685tr_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685tr.values = true := by
  decide +kernel
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3685tl c3685tr (by decide +kernel) c3685tl_closed c3685tr_closed
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 25487365497
noncomputable def c3686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce3f383f23038cce03c43f100c03f00ff0cf2
noncomputable def c3686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ffc0fc0ff33cc3f33fcf0ff
noncomputable def c3686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3686tl c3686tr
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3686t⟩
theorem c3686tl_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686tl.values = true := by
  decide +kernel
theorem c3686tr_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686tr.values = true := by
  decide +kernel
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3686tl c3686tr (by decide +kernel) c3686tl_closed c3686tr_closed
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
noncomputable def c3687M : Machine 4 := unpackMachine4 5007365537
noncomputable def c3687tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa600fbac1aaa40000e0995a80fbaa90001778ca054ca80fbaa9ad6a03eeaa6b550007dc85320001f78000001377940000000060000026ef1806554001f7200000003281
noncomputable def c3687tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5320000309c055013763f0154000120d955000091fad54000247d4ca800756e656a001d5b80028009baa000a0001438002a6ef50e2a98002617ab5a800756e
noncomputable def c3687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1721208144770) c3687tl c3687tr
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1374dde00240038000), (unpackWindows 10 3 5 0x2b5ab2b5532aa640aa656aa655402a80028000), c3687t⟩
theorem c3687tl_closed : every (GhostNGram.checkLocal c3687M c3687S 2) c3687tl.values = true := by
  decide +kernel
theorem c3687tr_closed : every (GhostNGram.checkLocal c3687M c3687S 2) c3687tr.values = true := by
  decide +kernel
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 2) c3687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1721208144770) c3687tl c3687tr (by decide +kernel) c3687tl_closed c3687tr_closed
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 6287365537
noncomputable def c3688tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0519400fbbb82a1403eeee231400fbbb8000000006000001e6d180000003cda5331400fbbb8
noncomputable def c3688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa001e688002800040e000a79b5038a8c9f778a18c627dde2873189f778a146627dde2840541f77ca9
noncomputable def c3688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81408641) c3688tll c3688tlr
noncomputable def c3688trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43a80000e0ca8c80fb45e01500000e0f31880fb45eca1c001f7490a70007dd28c6203ed17919880fb45e
noncomputable def c3688trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4650001ddbe314000776fcc50001ddbc05400f35378a1c000287f2870000a1f429c000287ca85000774f
noncomputable def c3688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1437203432323) c3688trl c3688trr
noncomputable def c3688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2372701027794) c3688tl c3688tr
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb01e679b40038000), (unpackWindows 14 3 5 0xa8ca331cc6318c50a7650e8a1c542919466288c5002a00028000), c3688t⟩
theorem c3688tll_closed : every (GhostNGram.checkLocal c3688M c3688S 2) c3688tll.values = true := by
  decide +kernel
theorem c3688tlr_closed : every (GhostNGram.checkLocal c3688M c3688S 2) c3688tlr.values = true := by
  decide +kernel
theorem c3688tl_closed : every (GhostNGram.checkLocal c3688M c3688S 2) c3688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81408641) c3688tll c3688tlr (by decide +kernel) c3688tll_closed c3688tlr_closed
theorem c3688trl_closed : every (GhostNGram.checkLocal c3688M c3688S 2) c3688trl.values = true := by
  decide +kernel
theorem c3688trr_closed : every (GhostNGram.checkLocal c3688M c3688S 2) c3688trr.values = true := by
  decide +kernel
theorem c3688tr_closed : every (GhostNGram.checkLocal c3688M c3688S 2) c3688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1437203432323) c3688trl c3688trr (by decide +kernel) c3688trl_closed c3688trr_closed
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 2) c3688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2372701027794) c3688tl c3688tr (by decide +kernel) c3688tl_closed c3688tr_closed
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 10127365537
noncomputable def c3689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8f3103c43f10ff0ffc00c03f033f0c31
noncomputable def c3689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc0cf00fc33cccef3cbff23038fce
noncomputable def c3689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3689tl c3689tr
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3689t⟩
theorem c3689tl_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tl.values = true := by
  decide +kernel
theorem c3689tr_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tr.values = true := by
  decide +kernel
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3689tl c3689tr (by decide +kernel) c3689tl_closed c3689tr_closed
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 11407365537
noncomputable def c3690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf20ff00f100c03f003f03f1
noncomputable def c3690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3690tl c3690tr
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3690t⟩
theorem c3690tl_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690tl.values = true := by
  decide +kernel
theorem c3690tr_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690tr.values = true := by
  decide +kernel
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3690tl c3690tr (by decide +kernel) c3690tl_closed c3690tr_closed
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 12687365537
noncomputable def c3691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce3f38f0e3fc8c0e03383f103c83fc00c03f003c4cf2
noncomputable def c3691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3f0f3cfcf333c0ccc333ccc00f
noncomputable def c3691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3691tl c3691tr
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3691t⟩
theorem c3691tl_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691tl.values = true := by
  decide +kernel
theorem c3691tr_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691tr.values = true := by
  decide +kernel
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3691tl c3691tr (by decide +kernel) c3691tl_closed c3691tr_closed
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 19087365537
noncomputable def c3692tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16fa0007a4e7d28001e9380029e2d40e000a001e2890b78007a4e0000000ca0400045a3281000000006000001e2d180000003c5a50002800040e
noncomputable def c3692tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a16001df1df4a000099fa528000267c05400f15b7a5260000e0d0b7800099f01500000e0d6f980003837d260000e0d6fa000099f
noncomputable def c3692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362801230) c3692tl c3692tr
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278b40038000), (unpackWindows 8 3 5 0xa528fa516fa216f2a1602a00028000), c3692t⟩
theorem c3692tl_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692tl.values = true := by
  decide +kernel
theorem c3692tr_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692tr.values = true := by
  decide +kernel
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362801230) c3692tl c3692tr (by decide +kernel) c3692tl_closed c3692tr_closed
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 22927365537
noncomputable def c3693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13ff3ffc00c03f00ff00f1
noncomputable def c3693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffffcec0cf03f333bccef3c8c0ef038fce
noncomputable def c3693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3693tl c3693tr
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3693t⟩
theorem c3693tl_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693tl.values = true := by
  decide +kernel
theorem c3693tr_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693tr.values = true := by
  decide +kernel
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3693tl c3693tr (by decide +kernel) c3693tl_closed c3693tr_closed
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 24207365537
noncomputable def c3694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0cccce3f3b03f3fc83f133c83fc00c03f003c4c0e
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3694t⟩
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694t.values = true := by
  decide +kernel
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 25487365537
noncomputable def c3695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf383f23038cce03c43f100c03f00ff0cf2
noncomputable def c3695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c3695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3695tl c3695tr
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3695t⟩
theorem c3695tl_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695tl.values = true := by
  decide +kernel
theorem c3695tr_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695tr.values = true := by
  decide +kernel
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3695tl c3695tr (by decide +kernel) c3695tl_closed c3695tr_closed
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 2447365557
noncomputable def c3696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc4c0f1f03c40ff130ff3c3fc000c3003c00ff000f1
noncomputable def c3696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cf3cefcf38c0330c03b300efffc430f2cc3c833ce
noncomputable def c3696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3696tl c3696tr
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3696t⟩
theorem c3696tl_closed : every (GhostNGram.checkLocal c3696M c3696S 2) c3696tl.values = true := by
  decide +kernel
theorem c3696tr_closed : every (GhostNGram.checkLocal c3696M c3696S 2) c3696tr.values = true := by
  decide +kernel
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 2) c3696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3696tl c3696tr (by decide +kernel) c3696tl_closed c3696tr_closed
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 5007365557
noncomputable def c3697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc4cff1f3fc40ff1003c700f1c3fc4c3fc00ff303fc30fc0003000fc303f0f0fc3c3fc
noncomputable def c3697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033cc0333033ff3ceccf38f3ce000cc300ecc3cb000ec03c8fff1fffc400f20c3c833ce
noncomputable def c3697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3697tl c3697tr
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3697t⟩
theorem c3697tl_closed : every (GhostNGram.checkLocal c3697M c3697S 2) c3697tl.values = true := by
  decide +kernel
theorem c3697tr_closed : every (GhostNGram.checkLocal c3697M c3697S 2) c3697tr.values = true := by
  decide +kernel
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 2) c3697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3697tl c3697tr (by decide +kernel) c3697tl_closed c3697tr_closed
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 6287365557
noncomputable def c3698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc4cff1f3fc40ff1003c700f1c3fc4c3fc00ff303fc30fc0003000fc303f0f0fc3c3fc
noncomputable def c3698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033f000f3033c00333cf3bf3ce300cc33cecc3c8300ec03c8fff1fffc400f20c3cb33ce
noncomputable def c3698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3698tl c3698tr
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3698t⟩
theorem c3698tl_closed : every (GhostNGram.checkLocal c3698M c3698S 2) c3698tl.values = true := by
  decide +kernel
theorem c3698tr_closed : every (GhostNGram.checkLocal c3698M c3698S 2) c3698tr.values = true := by
  decide +kernel
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 2) c3698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3698tl c3698tr (by decide +kernel) c3698tl_closed c3698tr_closed
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 11407365557
noncomputable def c3699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038f3233c8ff203c43f100c00fc0ff0c32
noncomputable def c3699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3699tl c3699tr
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3699t⟩
theorem c3699tl_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tl.values = true := by
  decide +kernel
theorem c3699tr_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tr.values = true := by
  decide +kernel
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3699tl c3699tr (by decide +kernel) c3699tl_closed c3699tr_closed
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 12687365557
noncomputable def c3700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce3f38f0e3fc8c0e03383f103c83fc00c03f003c4cf2
noncomputable def c3700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3f0f3cfcf333c0ccc333ccc00f
noncomputable def c3700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3700tl c3700tr
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3700t⟩
theorem c3700tl_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700tl.values = true := by
  decide +kernel
theorem c3700tr_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700tr.values = true := by
  decide +kernel
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3700tl c3700tr (by decide +kernel) c3700tl_closed c3700tr_closed
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 17807365557
noncomputable def c3701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc43ff1cffc4fff1f0ff000f1000c003fc30ff00ff1
noncomputable def c3701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fffcf38c033303fc33cecc3c8300ecc038f3ce
noncomputable def c3701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3701tl c3701tr
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3701t⟩
theorem c3701tl_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701tl.values = true := by
  decide +kernel
theorem c3701tr_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701tr.values = true := by
  decide +kernel
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3701tl c3701tr (by decide +kernel) c3701tl_closed c3701tr_closed
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 19087365557
noncomputable def c3702tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff1003c700f103fc4c3fc000c003fcc0ff3c3fc
noncomputable def c3702tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce0c3cb30f20c038fff1f3fc43ff1cffc7fff1
noncomputable def c3702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c3702tll c3702tlr
noncomputable def c3702trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033ccf38f3cefcf3b30ce3033bc0ce0c33833ce
noncomputable def c3702trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff303f303ff003fcc0ccf033000fcc03f
noncomputable def c3702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c3702trl c3702trr
noncomputable def c3702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c3702tl c3702tr
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3702t⟩
theorem c3702tll_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tll.values = true := by
  decide +kernel
theorem c3702tlr_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tlr.values = true := by
  decide +kernel
theorem c3702tl_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c3702tll c3702tlr (by decide +kernel) c3702tll_closed c3702tlr_closed
theorem c3702trl_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702trl.values = true := by
  decide +kernel
theorem c3702trr_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702trr.values = true := by
  decide +kernel
theorem c3702tr_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c3702trl c3702trr (by decide +kernel) c3702trl_closed c3702trr_closed
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c3702tl c3702tr (by decide +kernel) c3702tl_closed c3702tr_closed
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 24207365557
noncomputable def c3703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0333338fcec0fccf23fc80f100c03fc0fc4c0e
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3703t⟩
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703t.values = true := by
  decide +kernel
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 25487365557
noncomputable def c3704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf383f23038cce03c43f100c03f00ff0cf2
noncomputable def c3704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c3704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3704tl c3704tr
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3704t⟩
theorem c3704tl_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704tl.values = true := by
  decide +kernel
theorem c3704tr_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704tr.values = true := by
  decide +kernel
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3704tl c3704tr (by decide +kernel) c3704tl_closed c3704tr_closed
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 5007365577
noncomputable def c3705tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf38ca067350135cc0541804d73000000003281015404d7300b350135cc00000000060000055e7180000004d5e521350135cc0
noncomputable def c3705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e2aa09ae66c66a826b99b100009abce0a139a6b99a901669ae66a5509a6b99a92ce69ae66a6739a6b99a9
noncomputable def c3705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711694761) c3705tll c3705tlr
noncomputable def c3705trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ce604d559a0c80009ada016604d559950981355662aa004d58f8aa80009ada9aa00002c9a0c80000b26000a0026aaa6a80009ada
noncomputable def c3705trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x150600098572cd4002615e13500098579cd4002615d90b00004839ce604d55980550000483542c000120c05526af81f
noncomputable def c3705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2283179038054) c3705trl c3705trr
noncomputable def c3705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761165070) c3705tl c3705tr
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5e0026af38000), (unpackWindows 15 3 5 0x139ce1399673542602ce0c84d502aa0a832735426a2cd402a80028000), c3705t⟩
theorem c3705tll_closed : every (GhostNGram.checkLocal c3705M c3705S 2) c3705tll.values = true := by
  decide +kernel
theorem c3705tlr_closed : every (GhostNGram.checkLocal c3705M c3705S 2) c3705tlr.values = true := by
  decide +kernel
theorem c3705tl_closed : every (GhostNGram.checkLocal c3705M c3705S 2) c3705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711694761) c3705tll c3705tlr (by decide +kernel) c3705tll_closed c3705tlr_closed
theorem c3705trl_closed : every (GhostNGram.checkLocal c3705M c3705S 2) c3705trl.values = true := by
  decide +kernel
theorem c3705trr_closed : every (GhostNGram.checkLocal c3705M c3705S 2) c3705trr.values = true := by
  decide +kernel
theorem c3705tr_closed : every (GhostNGram.checkLocal c3705M c3705S 2) c3705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2283179038054) c3705trl c3705trr (by decide +kernel) c3705trl_closed c3705trr_closed
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 2) c3705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761165070) c3705tl c3705tr (by decide +kernel) c3705tl_closed c3705tr_closed
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 6287365577
noncomputable def c3706tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf38ca04002a7b99a986d404f7301506013dcc00000000ca04b35013dcc09cd404f730000001357940000000060000055e7180015404f7303735013dcc0
noncomputable def c3706tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050e000b579d43a6a827b9db1daa09ee76c400026af38286e69ee66a550da7b99a92ce69ee66a6739a7b99a9dce69ee66a4aa827b9db1
noncomputable def c3706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24066628009) c3706tll c3706tlr
noncomputable def c3706trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x150d813d5660154000120e739813d566dce604f559a1b9813d56683200027b68059813d5662aa00027b6a6a80009edadaa00027b68b39813d566
noncomputable def c3706trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3735000987786d400261dd50600098572cd400261de7350009877daa00002c9e0c80000b27642c000120c05526af81f9aa00002c9caa8013563f
noncomputable def c3706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1446061802627) c3706trl c3706trr
noncomputable def c3706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671128234) c3706tl c3706tr
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9e81354d5e0026af38000), (unpackWindows 18 3 5 0x150dc373dce739ccb3980b38321b5426a8155054190dab7354e6a2cd402a80028000), c3706t⟩
theorem c3706tll_closed : every (GhostNGram.checkLocal c3706M c3706S 2) c3706tll.values = true := by
  decide +kernel
theorem c3706tlr_closed : every (GhostNGram.checkLocal c3706M c3706S 2) c3706tlr.values = true := by
  decide +kernel
theorem c3706tl_closed : every (GhostNGram.checkLocal c3706M c3706S 2) c3706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24066628009) c3706tll c3706tlr (by decide +kernel) c3706tll_closed c3706tlr_closed
theorem c3706trl_closed : every (GhostNGram.checkLocal c3706M c3706S 2) c3706trl.values = true := by
  decide +kernel
theorem c3706trr_closed : every (GhostNGram.checkLocal c3706M c3706S 2) c3706trr.values = true := by
  decide +kernel
theorem c3706tr_closed : every (GhostNGram.checkLocal c3706M c3706S 2) c3706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1446061802627) c3706trl c3706trr (by decide +kernel) c3706trl_closed c3706trr_closed
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 2) c3706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671128234) c3706tl c3706tr (by decide +kernel) c3706tl_closed c3706tr_closed
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 10127365577
noncomputable def c3707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c83f13cc40f1f0c8ffc30c4cfc00c03f00ff0331
noncomputable def c3707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33c3ce3f38c0e3fcbff2333b033
noncomputable def c3707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3707tl c3707tr
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3707t⟩
theorem c3707tl_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707tl.values = true := by
  decide +kernel
theorem c3707tr_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707tr.values = true := by
  decide +kernel
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3707tl c3707tr (by decide +kernel) c3707tl_closed c3707tr_closed
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 11407365577
noncomputable def c3708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc8c323cc8cf20ff00f100c03f003f03f1
noncomputable def c3708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333c38cce3f3b0f3
noncomputable def c3708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3708tl c3708tr
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3708t⟩
theorem c3708tl_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tl.values = true := by
  decide +kernel
theorem c3708tr_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tr.values = true := by
  decide +kernel
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3708tl c3708tr (by decide +kernel) c3708tl_closed c3708tr_closed
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 12687365577
noncomputable def c3709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce3338c0e0fc8ff23c383f103c83fc00c03f003c4cf2
noncomputable def c3709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c3709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3709tl c3709tr
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3709t⟩
theorem c3709tl_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tl.values = true := by
  decide +kernel
theorem c3709tr_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tr.values = true := by
  decide +kernel
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3709tl c3709tr (by decide +kernel) c3709tl_closed c3709tr_closed
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 17807365577
noncomputable def c3710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcb33f20c3c80ff1cc0cb30f233ff0c3fc03ff0c0fc000c00ff000ff000f1
noncomputable def c3710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff300ff3fce300ccc0ffccf3b30ce0cf38300e0ffcb3ff2cc0383fce
noncomputable def c3710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3710tl c3710tr
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3710t⟩
theorem c3710tl_closed : every (GhostNGram.checkLocal c3710M c3710S 2) c3710tl.values = true := by
  decide +kernel
theorem c3710tr_closed : every (GhostNGram.checkLocal c3710M c3710S 2) c3710tr.values = true := by
  decide +kernel
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 2) c3710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3710tl c3710tr (by decide +kernel) c3710tl_closed c3710tr_closed
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
