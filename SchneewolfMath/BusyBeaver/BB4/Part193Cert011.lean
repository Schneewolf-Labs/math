import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c988M : Machine 4 := unpackMachine4 126631277
noncomputable def c988tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000030f3f00ffc33ff0cc3c033f0000c030300c3c333f0
noncomputable def c988tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c0cc0c33330cc33c3000cc300300f0cc3c3300cc
noncomputable def c988tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196620) c988tlll c988tllr
noncomputable def c988tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cd00f3400f1c03c400cdc3f30cfcc30f3033cc03f303fcc
noncomputable def c988tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc80032c00c8033233f343fcd30f340fcdc3f373fcd
noncomputable def c988tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c988tlrl c988tlrr
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c988tll c988tlr
noncomputable def c988trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff2000fb03f230fc80ff20fccb3f3203ccb0f3233cc803f2
noncomputable def c988trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8c0fe00ffb03fe33cf800fe300f80f3ec3cfb00fe
noncomputable def c988trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c988trll c988trlr
noncomputable def c988trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc30f30f30c30330f0cc3c030cc0c3c3ff8cffe0030c30c3
noncomputable def c988trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f0fc333f0c3fc30cf0f33c300f0f03c330f0c0fc3
noncomputable def c988trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c988trrl c988trrr
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0x330ccc00), c988t⟩
theorem c988tlll_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlll.values = true := by
  decide +kernel
theorem c988tllr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tllr.values = true := by
  decide +kernel
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196620) c988tlll c988tllr (by decide +kernel) c988tlll_closed c988tllr_closed
theorem c988tlrl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlrl.values = true := by
  decide +kernel
theorem c988tlrr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlrr.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c988tlrl c988tlrr (by decide +kernel) c988tlrl_closed c988tlrr_closed
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trll_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trll.values = true := by
  decide +kernel
theorem c988trlr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trlr.values = true := by
  decide +kernel
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c988trll c988trlr (by decide +kernel) c988trll_closed c988trlr_closed
theorem c988trrl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trrl.values = true := by
  decide +kernel
theorem c988trrr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trrr.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c988trrl c988trrr (by decide +kernel) c988trrl_closed c988trrr_closed
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 126639277
noncomputable def c989tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cc3cf3330ccf033030cc0cf33000c3003000f0000c03030c03c0c0cc
noncomputable def c989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c03340032c00c8c3f1f0fc403f1003c700f1c0fc400cd
noncomputable def c989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c989tll c989tlr
noncomputable def c989trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f8c0fe3ffcbfff2c00fbcff20ffcb0ff2f0fc80ff233fcb3ff2
noncomputable def c989trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf0ff3c3cc30c33c3ccf0cc0c3f030cc30300c0f0303f0c0c30c3
noncomputable def c989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c989trl c989trr
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c989t⟩
theorem c989tll_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tll.values = true := by
  decide +kernel
theorem c989tlr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tlr.values = true := by
  decide +kernel
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c989tll c989tlr (by decide +kernel) c989tll_closed c989tlr_closed
theorem c989trl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989trl.values = true := by
  decide +kernel
theorem c989trr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989trr.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c989trl c989trr (by decide +kernel) c989trl_closed c989trr_closed
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 126695277
noncomputable def c990tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21c3bb75311f70077d2c77dc01df4b3ff70077d2c01dc00034b1ce70000d2c00000000601da38000180000e000e0510e70077d2c
noncomputable def c990tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cef8eed874fb9c01ddba008f8eed87443be3bb61d10e700776e8fb9c000f5500045dbdd6401dc01ddba1ce700776e8
noncomputable def c990tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153954644) c990tlll c990tllr
noncomputable def c990tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x739c3bb7ae40038eedeb9021c3bb7ae50e70eedeb90000000ca04eed0003b9d47fe3bb61d1dff8eed874fffe3bb61d1ced0003b9d
noncomputable def c990tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5dbdc9e00000194e08078000058e73b40001638eed000038247dc3bb7ae5df70eedeb9ffdc3bb7ae5ced0000382
noncomputable def c990tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4322631802553) c990tlrl c990tlrr
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4324913502324) c990tll c990tlr
noncomputable def c990trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x77dd76f7ee9ce75dbdfbafb9d76f7ee91f75dbdfba001176f7ee80875dbdfba77e001dd6dbff800775b643b401dd6d90e75dbdfba
noncomputable def c990trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3eed0003ade77ff76f7eebfffddbdfba73b4000eb7beefddbdfba023f76f7ee90efddbdfba73bf76f7ee91ffddbdfba
noncomputable def c990trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4395728887738) c990trll c990trlr
noncomputable def c990trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x439c002ddad1ff8eeb74377fe3badd0ffff8eeb74343be3badd0dcef8eeb7430000dee500c003800b743023e3badd0feef8eeb743
noncomputable def c990trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ff7007576bfb9c01d5dad1f7007576b77dc01d5dad0e7007576bfb9c002ddac0870eeb76b001176cddadce7007576b
noncomputable def c990trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153985899) c990trrl c990trrr
noncomputable def c990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37865052662) c990trl c990trr
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1234803586486) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5dbd00ee3bb40018000), (unpackWindows 20 3 5 0xfffeeffd1fffddf73be877c08fb9da3bb5ffb9df723eefb9ce7390e7010e01dc00200038000), c990t⟩
theorem c990tlll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlll.values = true := by
  decide +kernel
theorem c990tllr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tllr.values = true := by
  decide +kernel
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153954644) c990tlll c990tllr (by decide +kernel) c990tlll_closed c990tllr_closed
theorem c990tlrl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlrl.values = true := by
  decide +kernel
theorem c990tlrr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlrr.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4322631802553) c990tlrl c990tlrr (by decide +kernel) c990tlrl_closed c990tlrr_closed
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4324913502324) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990trll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trll.values = true := by
  decide +kernel
theorem c990trlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trlr.values = true := by
  decide +kernel
theorem c990trl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4395728887738) c990trll c990trlr (by decide +kernel) c990trll_closed c990trlr_closed
theorem c990trrl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trrl.values = true := by
  decide +kernel
theorem c990trrr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trrr.values = true := by
  decide +kernel
theorem c990trr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153985899) c990trrl c990trrr (by decide +kernel) c990trrl_closed c990trrr_closed
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37865052662) c990trl c990trr (by decide +kernel) c990trl_closed c990trr_closed
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1234803586486) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 126703277
noncomputable def c991tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf3030cccc33033cc30030c0cc000c03030c0033c0cc
noncomputable def c991tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003200fc800fdc03f40032c0fc4c3f1003c700f100fc7c3f1
noncomputable def c991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c991tll c991tlr
noncomputable def c991trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff2c00f83ff2cffc8fff2c3fc8cff230fcbc3f203fcbcff2
noncomputable def c991trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0c33c3ccf0cf3c3f030c30c3303fbc0fe3030f30c3
noncomputable def c991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c991trl c991trr
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c991t⟩
theorem c991tll_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tll.values = true := by
  decide +kernel
theorem c991tlr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tlr.values = true := by
  decide +kernel
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c991tll c991tlr (by decide +kernel) c991tll_closed c991tlr_closed
theorem c991trl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991trl.values = true := by
  decide +kernel
theorem c991trr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991trr.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c991trl c991trr (by decide +kernel) c991trl_closed c991trr_closed
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 126711277
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c30c033ccc
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f03e330cff200c83f2cfcbff2
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 126719277
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd00cb0f1f3300f103f40ccc33000c00c0c30c030ccc
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0f03e030fff2cfc8ff200fb0c3
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 190575277
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fff2cfc8ff2c0fb0f1c037ccc00c0ccc03c43f2
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 190615277
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf8cc303343f2c0f80f1c03433000c0c30333330d
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 190623277
noncomputable def c996tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c996tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3333f0c0c333330ccc0333c0c0cc303f0c
noncomputable def c996tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c996tlll c996tllr
noncomputable def c996tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc43c31cf0c43031cf33333cccff333031
noncomputable def c996tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c34cc0d30c3400f1cccc43f31cfcc4c00d
noncomputable def c996tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c996tlrl c996tlrr
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c996tll c996tlr
noncomputable def c996trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc8c032330c8c3cd303340ccd33334cfcd
noncomputable def c996trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f8cff2300f803f2303c80cf2333c8c3f2
noncomputable def c996trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c996trll c996trlr
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0f33c30ff0c03c30f30f3cc30cf0c30c330ff8cffe033f8cf3e003f8c0fe333fb30c3
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c996t⟩
theorem c996tlll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlll.values = true := by
  decide +kernel
theorem c996tllr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tllr.values = true := by
  decide +kernel
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c996tlll c996tllr (by decide +kernel) c996tlll_closed c996tllr_closed
theorem c996tlrl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlrl.values = true := by
  decide +kernel
theorem c996tlrr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlrr.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c996tlrl c996tlrr (by decide +kernel) c996tlrl_closed c996tlrr_closed
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trll.values = true := by
  decide +kernel
theorem c996trlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trlr.values = true := by
  decide +kernel
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c996trll c996trlr (by decide +kernel) c996trll_closed c996trlr_closed
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 190631277
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33430dcc3400d3330fcc03c700d
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c997tll c997tlr
noncomputable def c997trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c320cc8fcd33343cdcf34032
noncomputable def c997trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0fec0f833eccfb3fe
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997trl.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997trr.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 190639277
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303233c80cdc3c700dc337cccc0c7c0c00c0c3033300f1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf030c0f303fc0f03e300cff20fcb3f2ffcbc03
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 190695277
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3fe330f03e0ff73fd0fcb0fe
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 190703277
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1c0f40fd03c4cf100c0ccc3f303f1
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff8cc30f0f0fecff43f2c0f83fe
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 190711277
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fd3333ccc00c0c30f0300f1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3ffcb03e330f3f233cbcf20fc8ff2
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 190719277
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c4030333303d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 254567277
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0f8cc303c403033303f2
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 1598567277
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03f03e3fcbff2330f0f10fcbccc00c0ccc03c73f2
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 5438567277
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f00f000fff2c0f8cc3cfcb0f10fcbccc00c0ccc03c4ff2
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 11838567277
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc80f100c0cccf3330f1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc3f30cc03c0f8003c00fc03
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 18238567277
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30f003c0f8003300cff20fcb3f203c40303333cccc3c7ff2
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 22078567277
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8ff10fcb03e03c4cf100c0ccc3f303f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcfc3cff8cc30f0f03f
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 24638567277
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303fc0f8cc303c403033303f2
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 446575277
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1fc30cccf33030ccc3000c00c0c303030f0c
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33fcbff2c0fb0f20fcb032c33403203cb3f2
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 446583277
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f13333ccc00c730c3c30c0c00c0c300c33f0c
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33fcbff2c0fb0f20fcb03203370cd03cb3f2
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 446591277
noncomputable def c1012tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf300fcc3333003cc30f30c0cc0c330000c3303000cc03330
noncomputable def c1012tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0c0fc33330c03c330f0cc0c30c30c0c033300c00c30330c
noncomputable def c1012tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c1012tlll c1012tllr
noncomputable def c1012tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcc003c433ccccf303fcc0f3333ccc0c33330cc3c330fccc
noncomputable def c1012tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032003c80ccdc3334cccd0f3c73cf1033c70cf1333c4c0cd
noncomputable def c1012tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1012tlrl c1012tlrr
noncomputable def c1012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c1012tll c1012tlr
noncomputable def c1012trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff2c3fc8c3f20cfcb33f2333c803f2303c80cf2c33cb03f2
noncomputable def c1012trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3ef3cfbc33e03cfb0f3e00cfb033ec00f8c03ef00f8c33e
noncomputable def c1012trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1012trll c1012trlr
noncomputable def c1012trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3c330c30c3cc30cf0c330ff8cffe333f803fec0ff8c0c3
noncomputable def c1012trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f0fc333f0c3fc30cf0f33c30f30f3cc33f30c0fc3
noncomputable def c1012trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c1012trrl c1012trrr
noncomputable def c1012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1012trl c1012trr
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1012t⟩
theorem c1012tlll_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tlll.values = true := by
  decide +kernel
theorem c1012tllr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tllr.values = true := by
  decide +kernel
theorem c1012tll_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c1012tlll c1012tllr (by decide +kernel) c1012tlll_closed c1012tllr_closed
theorem c1012tlrl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tlrl.values = true := by
  decide +kernel
theorem c1012tlrr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tlrr.values = true := by
  decide +kernel
theorem c1012tlr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1012tlrl c1012tlrr (by decide +kernel) c1012tlrl_closed c1012tlrr_closed
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c1012tll c1012tlr (by decide +kernel) c1012tll_closed c1012tlr_closed
theorem c1012trll_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012trll.values = true := by
  decide +kernel
theorem c1012trlr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012trlr.values = true := by
  decide +kernel
theorem c1012trl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1012trll c1012trlr (by decide +kernel) c1012trll_closed c1012trlr_closed
theorem c1012trrl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012trrl.values = true := by
  decide +kernel
theorem c1012trrr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012trrr.values = true := by
  decide +kernel
theorem c1012trr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c1012trrl c1012trrr (by decide +kernel) c1012trrl_closed c1012trrr_closed
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1012trl c1012trr (by decide +kernel) c1012trl_closed c1012trr_closed
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 446615277
noncomputable def c1013tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc3333003cc30f30c0cc0c330000c3303000cc03330
noncomputable def c1013tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c30330cccc300f0c00c33030ccfcc0300ccc030c30c
noncomputable def c1013tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1013tlll c1013tllr
noncomputable def c1013tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf333ccc3f33033cccc330f0cc0fc333f0c0c3303ccc
noncomputable def c1013tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd333c43cf1cf3c40cf1cff3000f1c03c70cf1
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1013tlrl c1013tlrr
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1013tll c1013tlr
noncomputable def c1013trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc80cf2c33c8ccf2003cb00f2c3334cccd300c8c0f2
noncomputable def c1013trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf8c03ef00f8c33e03fcb0ff230fc833f2ccfc8cff2
noncomputable def c1013trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1013trll c1013trlr
noncomputable def c1013trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30ccffe0c30f30c300ffb03fef3cf8c0fe333f8c3fe
noncomputable def c1013trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33c3cf30cfcc30cf0c0fc3
noncomputable def c1013trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c1013trrl c1013trrr
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1013t⟩
theorem c1013tlll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlll.values = true := by
  decide +kernel
theorem c1013tllr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tllr.values = true := by
  decide +kernel
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1013tlll c1013tllr (by decide +kernel) c1013tlll_closed c1013tllr_closed
theorem c1013tlrl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlrl.values = true := by
  decide +kernel
theorem c1013tlrr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlrr.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1013tlrl c1013tlrr (by decide +kernel) c1013tlrl_closed c1013tlrr_closed
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trll.values = true := by
  decide +kernel
theorem c1013trlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trlr.values = true := by
  decide +kernel
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1013trll c1013trlr (by decide +kernel) c1013trll_closed c1013trlr_closed
theorem c1013trrl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trrl.values = true := by
  decide +kernel
theorem c1013trrr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trrr.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c1013trrl c1013trrr (by decide +kernel) c1013trrl_closed c1013trrr_closed
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 446623277
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x22d41fda514b507f6943a795850b0000b58e1c3a700050b22d4342074007003305206c00080c81b958203141c0003000000000c0081c0003000009580c0001d80cc14
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1b2000d01d9d4003407400000c5015227708b52289dc22d4000603140548afa22d48a2be88b522d43420cc9d4cf08ad22d504eabc222be88b50889dc22d4
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 116555260596) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1b21f96d629d47e5b58803802e75ad606036d0b5a8341d4e00e60b9d68730000b0e1cc9582c3a7500007023a70d07d45b200007020000c51c0b58000db42
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x8b50cf0db52d433c36e2d53be88300760b58cc001f9583b8b541dc2ac8890cf5c2522433d70a2893bf5a2b760d0cdf803907e59e8a241dd70801c02d633
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 229797850990) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139254305569) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x4334ef7e541f41d9584130d060b00b603003000), (unpackWindows 14 2 6 0x8b552d22d3a78a2522222d6081b9d400e6c8007000), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 116555260596) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 229797850990) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139254305569) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 446631277
noncomputable def c1015tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00c3c330f00fcc30f3033cc33f30cccc0c3300ccc00330000c33030c0cc00f30
noncomputable def c1015tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c30330c00c30300ccc033030ccffc0f3f00ffc033f0cf3c0fcf0ccfc0fff0
noncomputable def c1015tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1015tlll c1015tllr
noncomputable def c1015tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fccccf303fcc3f3303ccccf33033cccc3333f0c0c330cf0c03c330f0c0fc30f0cc
noncomputable def c1015tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3433cd00f370ccd3333703cd303343cf1cf3c70cf1c03c40cf1333c40ccd
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1015tlrl c1015tlrr
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1015tll c1015tlr
noncomputable def c1015trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f32c3cc8cf32cccc8c3320ccc80f3200ccb3fcd300c8cfcd03f370fcd0ff370332
noncomputable def c1015trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc8cff2ccfc8c3f20cfc80ff200fcb0cf2333c8c0f2003cb00f2033cb03f2
noncomputable def c1015trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1015trll c1015trlr
noncomputable def c1015trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff830c3c0ff8ccfe00ff8c3fef3cfb0f3e33cfbc33ef00f8c33e03cf8c0fe
noncomputable def c1015trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc3c3f0f33c303f0ccfc33f30c3cc3cf30f0cc33c30c0cc33330c33c3
noncomputable def c1015trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c1015trrl c1015trrr
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1015t⟩
theorem c1015tlll_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tlll.values = true := by
  decide +kernel
theorem c1015tllr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tllr.values = true := by
  decide +kernel
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1015tlll c1015tllr (by decide +kernel) c1015tlll_closed c1015tllr_closed
theorem c1015tlrl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tlrl.values = true := by
  decide +kernel
theorem c1015tlrr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tlrr.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1015tlrl c1015tlrr (by decide +kernel) c1015tlrl_closed c1015tlrr_closed
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trll_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trll.values = true := by
  decide +kernel
theorem c1015trlr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trlr.values = true := by
  decide +kernel
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1015trll c1015trlr (by decide +kernel) c1015trll_closed c1015trlr_closed
theorem c1015trrl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trrl.values = true := by
  decide +kernel
theorem c1015trrr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trrr.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c1015trrl c1015trrr (by decide +kernel) c1015trrl_closed c1015trrr_closed
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 446639277
noncomputable def c1016tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c030f0cc3c03f30c3cc0cf30cfcc333300f0c33c30c30c00030cc0c00c30330c00f30
noncomputable def c1016tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cc0c30c30ccf030cc0c0f030030c03030300ccc0303ff00cfc333f0cffc30c0c
noncomputable def c1016tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1016tlll c1016tllr
noncomputable def c1016tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fccccf303fcc3f3303ccccf33033cccc3333f0c0c330cf0c03c330f0c0fc30f0cc
noncomputable def c1016tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccd033370ccdc03373cf100334c0cd333c40cf1c33c430f1c03c4c0f1cc3c43cf1
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1016tlrl c1016tlrr
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1016tll c1016tlr
noncomputable def c1016trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c800f2c03cb0f3230cc80f3233cc80332300c8cc32c3f3703cd30f340fcd33f370332
noncomputable def c1016trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33e330fbcc3e300fb0ff233fcbc03eccfc8c3f20cfc803f2c33c8ccf2c0fc80ff2
noncomputable def c1016trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1016trll c1016trlr
noncomputable def c1016trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f03ccc0c0f0330c0c0303c0c0c330330ff803fec0ff8c0fe33cfbcf3e333f8cffe
noncomputable def c1016trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0c33c3ccf0f0fc3cf30cf0c30f30c30c30fc0f3f03cc30cfcc3
noncomputable def c1016trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c1016trrl c1016trrr
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c1016t⟩
theorem c1016tlll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlll.values = true := by
  decide +kernel
theorem c1016tllr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tllr.values = true := by
  decide +kernel
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1016tlll c1016tllr (by decide +kernel) c1016tlll_closed c1016tllr_closed
theorem c1016tlrl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlrl.values = true := by
  decide +kernel
theorem c1016tlrr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlrr.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1016tlrl c1016tlrr (by decide +kernel) c1016tlrl_closed c1016tlrr_closed
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trll.values = true := by
  decide +kernel
theorem c1016trlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trlr.values = true := by
  decide +kernel
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1016trll c1016trlr (by decide +kernel) c1016trll_closed c1016trlr_closed
theorem c1016trrl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trrl.values = true := by
  decide +kernel
theorem c1016trrr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trrr.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c1016trrl c1016trrr (by decide +kernel) c1016trrl_closed c1016trrr_closed
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 446655277
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7f0c3333ccc0c3330c00c0c303030f0c
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 446695277
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff10c33033cc0ff30300c00c3033f0000c3303003fc00f0c
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c3fc330ff8cffe0c30c0ff2300f800f203ff4c03200fc8c0fe
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 446703277
noncomputable def c1019tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c333f300c033300cc3cc0cf30000c3303003cc03f30
noncomputable def c1019tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cc0f3333f0c0c33330ccc3c30cf0c0cc33330c03c303f0c
noncomputable def c1019tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1019tlll c1019tllr
noncomputable def c1019tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1c33c4ffcc003c700f13cf303fcc3f33033ccccf333fcc
noncomputable def c1019tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfd333f733f1303f40cfdc0fc4c3f10f3c73cf100fc433f1
noncomputable def c1019tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1019tlrl c1019tlrr
noncomputable def c1019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1019tll c1019tlr
noncomputable def c1019trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfc803f2c0fc8c3f2033cb0cf2003cb00f2303c8ccf2
noncomputable def c1019trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fe333f8cf3ef3cf8c0fecffc8c03ec3fc8cff20ffcbc03e
noncomputable def c1019trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1019trll c1019trlr
noncomputable def c1019trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c33c30ccffef3ff830c3f0ff80ffe00ffb03fe30ffb0ffe
noncomputable def c1019trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc33ff0f0fc333f0c3fc3ccf0cf3c3cf30cfcc30cf0c0fc3
noncomputable def c1019trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c1019trrl c1019trrr
noncomputable def c1019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249086) c1019trl c1019trr
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c1019t⟩
theorem c1019tlll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlll.values = true := by
  decide +kernel
theorem c1019tllr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tllr.values = true := by
  decide +kernel
theorem c1019tll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1019tlll c1019tllr (by decide +kernel) c1019tlll_closed c1019tllr_closed
theorem c1019tlrl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlrl.values = true := by
  decide +kernel
theorem c1019tlrr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlrr.values = true := by
  decide +kernel
theorem c1019tlr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1019tlrl c1019tlrr (by decide +kernel) c1019tlrl_closed c1019tlrr_closed
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1019tll c1019tlr (by decide +kernel) c1019tll_closed c1019tlr_closed
theorem c1019trll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trll.values = true := by
  decide +kernel
theorem c1019trlr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trlr.values = true := by
  decide +kernel
theorem c1019trl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1019trll c1019trlr (by decide +kernel) c1019trll_closed c1019trlr_closed
theorem c1019trrl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trrl.values = true := by
  decide +kernel
theorem c1019trrr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trrr.values = true := by
  decide +kernel
theorem c1019trr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c1019trrl c1019trrr (by decide +kernel) c1019trrl_closed c1019trrr_closed
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249086) c1019trl c1019trr (by decide +kernel) c1019trl_closed c1019trr_closed
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 446711277
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7f0c3333ccc0c3330c00c0c303030f0c
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 446719277
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c33c300fc8c032003c8c03e003c40f0c0c330300c000c3303000c30c0fd
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 510575277
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c3f83f2c0fb3fe0fc4fcc03c43f000c00f0333030d
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 510583277
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c4030333030d
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 510591277
noncomputable def c1024tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xa95256c6c31d0003890a94000e245a5000389001c948a140000000c00e1c000300007003285001db48a14
noncomputable def c1024tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1d3800cc1d82b6d25a9000000c5010006d214060ac9496a431d495b2318ad256c8c62b2525a918adb496a4
noncomputable def c1024tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 96991538284) c1024tlll c1024tllr
noncomputable def c1024tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xc623798ad00ca6661d472a99a095ad6a668254a949495390002503074002340c1d31d25254e5694949539
noncomputable def c1024tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1d38000702818a6662b4a829998ad5a0a6662b4c629998ad8188de62b4a823798ad5a08de62b58629998ad
noncomputable def c1024tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 104727025837) c1024tlrl c1024tlrr
noncomputable def c1024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 159853366301) c1024tll c1024tlr
noncomputable def c1024trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x72956e54a00c563750872802654aad60099528e3000090e0000c51c080012147021ca0002438030025d42
noncomputable def c1024trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x206158eb7aaec6d2a558031255b76618563ade9db1b4a95676c252a55a5b094a956aec252a55a5b1b4a956
noncomputable def c1024trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186182460746) c1024trll c1024trlr
noncomputable def c1024trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1d380252335a04a9ae6801c02502b00756340ae0612a6b9aad64958e58c612a6b9a6184a9ae68a812a6b9a
noncomputable def c1024trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x82b4a99acd6952a66b362b4a99accc752a66b300055b48cd8ad58de5b82b563796ca952a66b3
noncomputable def c1024trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 159853466163) c1024trrl c1024trrr
noncomputable def c1024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30755087254) c1024trl c1024trr
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 159853315842) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 6 0x4a956355b4956d2252009003000), (unpackWindows 17 2 6 0x82b62b5a52a55a02a031d818618318ad694e74e00c1ca007000), c1024t⟩
theorem c1024tlll_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tlll.values = true := by
  decide +kernel
theorem c1024tllr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tllr.values = true := by
  decide +kernel
theorem c1024tll_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 96991538284) c1024tlll c1024tllr (by decide +kernel) c1024tlll_closed c1024tllr_closed
theorem c1024tlrl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tlrl.values = true := by
  decide +kernel
theorem c1024tlrr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tlrr.values = true := by
  decide +kernel
theorem c1024tlr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 104727025837) c1024tlrl c1024tlrr (by decide +kernel) c1024tlrl_closed c1024tlrr_closed
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 159853366301) c1024tll c1024tlr (by decide +kernel) c1024tll_closed c1024tlr_closed
theorem c1024trll_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024trll.values = true := by
  decide +kernel
theorem c1024trlr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024trlr.values = true := by
  decide +kernel
theorem c1024trl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186182460746) c1024trll c1024trlr (by decide +kernel) c1024trll_closed c1024trlr_closed
theorem c1024trrl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024trrl.values = true := by
  decide +kernel
theorem c1024trrr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024trrr.values = true := by
  decide +kernel
theorem c1024trr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 159853466163) c1024trrl c1024trrr (by decide +kernel) c1024trrl_closed c1024trrr_closed
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30755087254) c1024trl c1024trr (by decide +kernel) c1024trl_closed c1024trr_closed
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 159853315842) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 510615277
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f03eccf830d00c0ccc03c43f2
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 510623277
noncomputable def c1026tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c1026tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc33330c0fc333c0c0c033300c0f030330c
noncomputable def c1026tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1026tlll c1026tllr
noncomputable def c1026tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c40c310f0c733cccc3303ccccf3333fcc
noncomputable def c1026tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c34030d30c373f31cccc40f310fcc400f1
noncomputable def c1026tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1026tlrl c1026tlrr
noncomputable def c1026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1026tll c1026tlr
noncomputable def c1026trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8cc3230cc8cfcd30334cccd30f34c032
noncomputable def c1026trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f8cff2300f803f2303c80cf2333c8c3f2
noncomputable def c1026trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1026trll c1026trlr
noncomputable def c1026trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0f33c30ff0c03c30f30f3cc30cf0c30c330ff8cffe033f8cf3e003f8c0fe333fb30c3
noncomputable def c1026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1026trl c1026trr
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1026t⟩
theorem c1026tlll_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tlll.values = true := by
  decide +kernel
theorem c1026tllr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tllr.values = true := by
  decide +kernel
theorem c1026tll_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1026tlll c1026tllr (by decide +kernel) c1026tlll_closed c1026tllr_closed
theorem c1026tlrl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tlrl.values = true := by
  decide +kernel
theorem c1026tlrr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tlrr.values = true := by
  decide +kernel
theorem c1026tlr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1026tlrl c1026tlrr (by decide +kernel) c1026tlrl_closed c1026tlrr_closed
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1026tll c1026tlr (by decide +kernel) c1026tll_closed c1026tlr_closed
theorem c1026trll_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trll.values = true := by
  decide +kernel
theorem c1026trlr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trlr.values = true := by
  decide +kernel
theorem c1026trl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1026trll c1026trlr (by decide +kernel) c1026trll_closed c1026trlr_closed
theorem c1026trr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trr.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1026trl c1026trr (by decide +kernel) c1026trl_closed c1026trr_closed
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 510631277
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334fcc03c430d33c0ff000c0c303cc0ccc
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c3fb3fe330f03e00c83320fcb33e
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
