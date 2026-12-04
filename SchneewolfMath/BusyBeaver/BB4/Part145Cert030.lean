import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2547M : Machine 4 := unpackMachine4 24706036477
noncomputable def c2547tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0300f0ccfcc0ff30ffcc0cf30f3cc00f30000c0f030c3cc03f30
noncomputable def c2547tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c4ccf1003c700f1033c4ff0cffc303f0c33c33cf0ccfc333031
noncomputable def c2547tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c2547tlll c2547tllr
noncomputable def c2547tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f73cfdc33f4ccfdf33f430fdcc3f4fcf10f3c73cf1ff3c40cfd
noncomputable def c2547tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f203fc803f2c0fc8c3f20fff73ffdff3f433fdccff4c032
noncomputable def c2547tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2547tlrl c2547tlrr
noncomputable def c2547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c2547tll c2547tlr
noncomputable def c2547trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f0fc3ccf0cf3c3fcf0cc3c3f0f0c03c333fcbcff2c0f0c33c3
noncomputable def c2547trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30ffcfcfcff3fffcffffc33c0ff3fc3f3f0c3fc33ff0c3f3f
noncomputable def c2547trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c2547trll c2547trlr
noncomputable def c2547trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fffc3ffff3fc03ffc0ffc3cffcf3fcccff033ff0cfff33fcfcff
noncomputable def c2547trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffffffffcfff0ffff3fff03fff0fffccffcf3fffcffccfff
noncomputable def c2547trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c2547trrl c2547trrr
noncomputable def c2547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c2547trl c2547trr
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2547t⟩
theorem c2547tlll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlll.values = true := by
  decide +kernel
theorem c2547tllr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllr.values = true := by
  decide +kernel
theorem c2547tll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c2547tlll c2547tllr (by decide +kernel) c2547tlll_closed c2547tllr_closed
theorem c2547tlrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrl.values = true := by
  decide +kernel
theorem c2547tlrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrr.values = true := by
  decide +kernel
theorem c2547tlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2547tlrl c2547tlrr (by decide +kernel) c2547tlrl_closed c2547tlrr_closed
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c2547tll c2547tlr (by decide +kernel) c2547tll_closed c2547tlr_closed
theorem c2547trll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trll.values = true := by
  decide +kernel
theorem c2547trlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlr.values = true := by
  decide +kernel
theorem c2547trl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c2547trll c2547trlr (by decide +kernel) c2547trll_closed c2547trlr_closed
theorem c2547trrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrl.values = true := by
  decide +kernel
theorem c2547trrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrr.values = true := by
  decide +kernel
theorem c2547trr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c2547trrl c2547trrr (by decide +kernel) c2547trrl_closed c2547trrr_closed
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c2547trl c2547trr (by decide +kernel) c2547trl_closed c2547trr_closed
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 25090036477
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0c8cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccffcfccff3ffcfcff
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 1294852477
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800fc3c4cfdc0cb3cc30c4c0c00c3c300f300f1
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 2574852477
noncomputable def c2550tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30fc3c3f00c03003f0000c030303c0c303f0
noncomputable def c2550tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fcf300031cc0c733cc30f33c3cc0cf30f3cc
noncomputable def c2550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c2550tll c2550tlr
noncomputable def c2550trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdcffc4fff1fffc7cff103fc70ff133fc43ff1
noncomputable def c2550trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f3033bc0ce0003c00ce0c3f730fd300cb00ce
noncomputable def c2550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c2550trl c2550trr
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2550t⟩
theorem c2550tll_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tll.values = true := by
  decide +kernel
theorem c2550tlr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlr.values = true := by
  decide +kernel
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c2550tll c2550tlr (by decide +kernel) c2550tll_closed c2550tlr_closed
theorem c2550trl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trl.values = true := by
  decide +kernel
theorem c2550trr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trr.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c2550trl c2550trr (by decide +kernel) c2550trl_closed c2550trr_closed
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 3854852477
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce003c032c3c4cfdc0cb3cc30c4c0c00c3c300f300f1
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 7694852477
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73cc3f33fcc3033c0c00c3030f0c03cc
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0c80cec338cfdc3c4cf1f3c7cfd
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 8974852477
noncomputable def c2553tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc333f0c0fc0c3f0f0fc030f0cc3c33030000c030303c0c003f0
noncomputable def c2553tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3303cc3ffc3fff00c033cff00ffc30ff0fcfc00ff033fc33ff0
noncomputable def c2553tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c2553tlll c2553tllr
noncomputable def c2553tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff30ffcc33f33cfcc0ff33f3cc03f3333ccf0f3033cc3cf330fcc
noncomputable def c2553tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf31c3cc7033130cc7c331f00c73031000c70031300c40331
noncomputable def c2553tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c2553tlrl c2553tlrr
noncomputable def c2553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c2553tll c2553tlr
noncomputable def c2553trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc400fd0ffc73ff13ffc70ff133fc700f1f3cc400f103fc7cff1
noncomputable def c2553trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff7cffdf0ff40ffdc3ff403fdc0ff430fd303f7c0fdcc3f4c3fd
noncomputable def c2553trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c2553trll c2553trlr
noncomputable def c2553trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3bc3cef033803cec0f3800cec033bfffdcfff4fffd300c8c0ce
noncomputable def c2553trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfc3f3f00cf00f3f03cf0003f000fc3f38cfcef3f3800cf
noncomputable def c2553trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2553trrl c2553trrr
noncomputable def c2553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2553trl c2553trr
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2553t⟩
theorem c2553tlll_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tlll.values = true := by
  decide +kernel
theorem c2553tllr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tllr.values = true := by
  decide +kernel
theorem c2553tll_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c2553tlll c2553tllr (by decide +kernel) c2553tlll_closed c2553tllr_closed
theorem c2553tlrl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tlrl.values = true := by
  decide +kernel
theorem c2553tlrr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tlrr.values = true := by
  decide +kernel
theorem c2553tlr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c2553tlrl c2553tlrr (by decide +kernel) c2553tlrl_closed c2553tlrr_closed
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c2553tll c2553tlr (by decide +kernel) c2553tll_closed c2553tlr_closed
theorem c2553trll_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trll.values = true := by
  decide +kernel
theorem c2553trlr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trlr.values = true := by
  decide +kernel
theorem c2553trl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c2553trll c2553trlr (by decide +kernel) c2553trll_closed c2553trlr_closed
theorem c2553trrl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trrl.values = true := by
  decide +kernel
theorem c2553trrr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trrr.values = true := by
  decide +kernel
theorem c2553trr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2553trrl c2553trrr (by decide +kernel) c2553trrl_closed c2553trrr_closed
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2553trl c2553trr (by decide +kernel) c2553trl_closed c2553trr_closed
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 10254852477
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce003c032c3c4cfdc0cb3cc30c4c0c00c3c300f300f1
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 14094852477
noncomputable def c2555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30fc3c3f00c03003f0000c030303c0c303f0
noncomputable def c2555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1fcf333031003c733cc30f33c3cc0cf30f3cc
noncomputable def c2555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c2555tll c2555tlr
noncomputable def c2555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd3ffc7fff1003f43ff1c3fc4cff1f3fc73ff1
noncomputable def c2555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ffc0ce000ff00cecc3f4c03200338c0ce
noncomputable def c2555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2555trl c2555trr
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2555t⟩
theorem c2555tll_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tll.values = true := by
  decide +kernel
theorem c2555tlr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tlr.values = true := by
  decide +kernel
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c2555tll c2555tlr (by decide +kernel) c2555tll_closed c2555tlr_closed
theorem c2555trl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555trl.values = true := by
  decide +kernel
theorem c2555trr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555trr.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2555trl c2555trr (by decide +kernel) c2555trl_closed c2555trr_closed
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 15374852477
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803fc3c4cfdc0cb3cc30c4c0c00c3c300f300f1
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 16654852477
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313f33fcc30c43cc00c3c3030333cc
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cec33b032c3c4cfdf3f4c32
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 21774852477
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803fc3c4cfdc0cb3cc30c4c0c00c3c300f300f1
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 542852477
noncomputable def c2559tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f601e73400028f31b3401f79a3b320add8003cd0015401c6c700003b31b1c000000006014728000180000a00014300006731b1c
noncomputable def c2559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeecd36e4003d1d2da1015a01d36e40038f34db92a8e0000a04000000328101f63ce734007dbb39cd001f79ce7340aa38003895
noncomputable def c2559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33774476496) c2559tll c2559tlr
noncomputable def c2559trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3a39aa80003a4838200019a38e08000668e916000eece63b4003e7398ed015a01e63b4003d1d98ed000e3ce63b40550000382
noncomputable def c2559trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19cd1d6c055007475b000a3cd1d6c0003b3475b002cece691800b6739a46016c01e691800b51d9a46002c3ce691800051d2403
noncomputable def c2559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733097245254) c2559trl c2559trr
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047743929) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x673976723ce68ec8079ce68ecd079a0074a3a59a380018000), (unpackWindows 6 3 5 0x5680aa2a8e001c0028000), c2559t⟩
theorem c2559tll_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559tll.values = true := by
  decide +kernel
theorem c2559tlr_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559tlr.values = true := by
  decide +kernel
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33774476496) c2559tll c2559tlr (by decide +kernel) c2559tll_closed c2559tlr_closed
theorem c2559trl_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559trl.values = true := by
  decide +kernel
theorem c2559trr_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559trr.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733097245254) c2559trl c2559trr (by decide +kernel) c2559trl_closed c2559trr_closed
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047743929) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 1182852477
noncomputable def c2560tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa3800028100012a66c700005299b1c000a3a66cd00550071b1c000000006014728000180000a00014300003e59b1c
noncomputable def c2560tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000e08003ca94cbd000f4a532f4003be54cbd2a8e000e254003d1f2ca5015a01d32f40038e94cbd
noncomputable def c2560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2560tll c2560tlr
noncomputable def c2560trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cf95299800b51f2a66016c01d29980028e8f6aa00012a3ce08000528f38200014a3e458aab0003a46
noncomputable def c2560trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14a51f6c0028e947db00012a51f6c05500747db002d2a5299800b5294a66000147c920c0003e547db
noncomputable def c2560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2968078950) c2560trl c2560trr
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65311618) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x529495283a51f2a0074a3e54a3c0018000), (unpackWindows 4 3 5 0x154551c0028000), c2560t⟩
theorem c2560tll_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tll.values = true := by
  decide +kernel
theorem c2560tlr_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tlr.values = true := by
  decide +kernel
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2560tll c2560tlr (by decide +kernel) c2560tll_closed c2560tlr_closed
theorem c2560trl_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560trl.values = true := by
  decide +kernel
theorem c2560trr_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560trr.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2968078950) c2560trl c2560trr (by decide +kernel) c2560trl_closed c2560trr_closed
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65311618) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 1326852477
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73cc3f33fcc3033c0c00c3030f0c03cc
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c80fec3f8cfdc3c4cf1f3c7cfd
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 2606852477
noncomputable def c2562tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc333f03cfc3f3f00c3c330f0000c330303c0c033f0
noncomputable def c2562tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f30300c00f3303cccffc0fff033fc3cff00ffc3fff0
noncomputable def c2562tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c2562tlll c2562tllr
noncomputable def c2562tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff30cfccf3f303fccfcf300fcc0cf3333cc3cf330fcc
noncomputable def c2562tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff103fc70ff133fc400f1fff30c031cc0c700f1
noncomputable def c2562tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2562tlrl c2562tlrr
noncomputable def c2562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2562tll c2562tlr
noncomputable def c2562trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ff430fdcc3f403fd300f4c0fdcffc4fff1fffc7c0fd
noncomputable def c2562trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffd0fff73ffd3fff4cffdf0ff40ffdc3ff7cffd
noncomputable def c2562trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2562trll c2562trlr
noncomputable def c2562trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff8c3fef0ff80ffef03f803fe003fb00fe303fb03fe
noncomputable def c2562trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c30cff3ff8300fcc03f30cf
noncomputable def c2562trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2562trrl c2562trrr
noncomputable def c2562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2562trl c2562trr
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2562t⟩
theorem c2562tlll_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tlll.values = true := by
  decide +kernel
theorem c2562tllr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tllr.values = true := by
  decide +kernel
theorem c2562tll_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c2562tlll c2562tllr (by decide +kernel) c2562tlll_closed c2562tllr_closed
theorem c2562tlrl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tlrl.values = true := by
  decide +kernel
theorem c2562tlrr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tlrr.values = true := by
  decide +kernel
theorem c2562tlr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2562tlrl c2562tlrr (by decide +kernel) c2562tlrl_closed c2562tlrr_closed
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2562tll c2562tlr (by decide +kernel) c2562tll_closed c2562tlr_closed
theorem c2562trll_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562trll.values = true := by
  decide +kernel
theorem c2562trlr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562trlr.values = true := by
  decide +kernel
theorem c2562trl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2562trll c2562trlr (by decide +kernel) c2562trll_closed c2562trlr_closed
theorem c2562trrl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562trrl.values = true := by
  decide +kernel
theorem c2562trrr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562trrr.values = true := by
  decide +kernel
theorem c2562trr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2562trrl c2562trrr (by decide +kernel) c2562trrl_closed c2562trrr_closed
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2562trl c2562trr (by decide +kernel) c2562trl_closed c2562trr_closed
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 3886852477
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c0fc3c4cfdc0cb3cc30c4c0c00c3c300f300f1
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 7726852477
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc0c80fe33f40f1c3c4032cf30c0c0f3000c00c3c30c030c31
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 14126852477
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c3fc3c4cfdc0cb3cc30c4c0c00c3c300f300f1
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 15406852477
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4fccff303cc00c3c3030333cc
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3fbcfd03c70f133f7032
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 16686852477
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313f33fcc30c43cc00c3c3030333cc
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3fb032c3c4cfdf3f7c32
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 21806852477
noncomputable def c2568tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc033f0ccfc0f3f0c0fc0c3f0000c0f03000fc3c3f0
noncomputable def c2568tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f33fff00c03003cc0ffc33ff0c3fc0cff0f3fc0fff0
noncomputable def c2568tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c2568tlll c2568tllr
noncomputable def c2568tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff330fcc33f33cfcc3cf33f3ccf0f3033ccccf300fcc
noncomputable def c2568tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff103fc70ff133fc400f13ff33ffcccc0c700f1
noncomputable def c2568tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c2568tlrl c2568tlrr
noncomputable def c2568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c2568tll c2568tlr
noncomputable def c2568trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff7c0fd0c3f730fd003f700fdcffc4fff1fffc4c0fd
noncomputable def c2568trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff43ffdcfff4fffdc3ff4cffd30ff7c3fd03ff7cffd
noncomputable def c2568trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2568trll c2568trlr
noncomputable def c2568trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff8c3fef0ff80ffef03f803fe003fb00fe303fb03fe
noncomputable def c2568trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fff0cfff33ff0fffc30fff3ff8303fcc0ff30ff
noncomputable def c2568trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2568trrl c2568trrr
noncomputable def c2568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2568trl c2568trr
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2568t⟩
theorem c2568tlll_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tlll.values = true := by
  decide +kernel
theorem c2568tllr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tllr.values = true := by
  decide +kernel
theorem c2568tll_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c2568tlll c2568tllr (by decide +kernel) c2568tlll_closed c2568tllr_closed
theorem c2568tlrl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tlrl.values = true := by
  decide +kernel
theorem c2568tlrr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tlrr.values = true := by
  decide +kernel
theorem c2568tlr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c2568tlrl c2568tlrr (by decide +kernel) c2568tlrl_closed c2568tlrr_closed
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c2568tll c2568tlr (by decide +kernel) c2568tll_closed c2568tlr_closed
theorem c2568trll_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568trll.values = true := by
  decide +kernel
theorem c2568trlr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568trlr.values = true := by
  decide +kernel
theorem c2568trl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2568trll c2568trlr (by decide +kernel) c2568trll_closed c2568trlr_closed
theorem c2568trrl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568trrl.values = true := by
  decide +kernel
theorem c2568trrr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568trrr.values = true := by
  decide +kernel
theorem c2568trr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2568trrl c2568trrr (by decide +kernel) c2568trrl_closed c2568trrr_closed
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2568trl c2568trr (by decide +kernel) c2568trl_closed c2568trr_closed
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 23086852477
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe30ff032c3c4cfd03fb3cc30c4c0c00c3c300f300f1
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 1214852477
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd03c70f133f73cc3f30c0c00c3c300f30c31
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcc3fecff83f33fc80fec0c83f2cfcb0fe
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 1294860477
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc7cff103fc400f1c03c70ff1fcf3333cc3cf30300c000c0f0300cf333031
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cec003cc03230ff7c3fd3033b30fd00ff7fff1cffc4fff10c3f703fd
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 3854860477
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c03c73031003c40ff1fcf3333cc3cf30300c000c0f0300cf303031
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b000f300cbc3fd000c8c0cec0ff730fd00ff7fff1cffc4fff10c3f4c3fd
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 7694860477
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f10c3c730f1cc0c4f3ccfcf3000f1fc030300c3c033c030000c0c0303c0c033cc
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f3033bc0ce300c8c3fdf0ff7c032cc3f7fff10c3f73ff103fc43ff13ffc403fd
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 10254860477
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc73031003c40ff10cf30f3cc000c0f0300c033f3cc
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cec003cc032f00c8c0ce00ff4c3fdfffc430fdcc3f7c3fd
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 15374860477
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c03c73031003c40ff1fcf3333cc3cf30300c000c0f0300cf303031
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b003f300c8c3fdf0ff4c0ce00ff430fdcc3f4fff10ffc73ff1fffc703fd
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 21774860477
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c40ff1cc0c400f1303c433cc3cf30300c000c0f030cc033f3cc
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033b003ff0ff4c0323033b30fd00ff7fff1cffc4fff10c3f4c3fd
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 2) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 2) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 2) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 1326860477
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f103fc400f1fcf3330310c3c4f00c0cf30f030000c0c0300c030f3cc
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fecc03fc032f0ff4c032303fb30fd00ff7fff1cffc4fff10c3f4c3fd
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 2) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 2) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 2) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 3886860477
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc73031003c40ff10cf30f3cc000c0f0300c033f3cc
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03cc032303fbc0fe00ff4c3fdfffc430fdcc3f7c3fd
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 7726860477
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc40ff1c3fc400f10c0c73031c03c4f3cc0cf3333ccf003000303c0c0c00c0c033f3cc
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300f303fbc0fec00c8c3fdf0ff4c03200ff430fdcc3f4fff10ffc73ff1fffc703fd
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 9006860477
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff13c3c7f0f10c3c73031003c730f13cf33f00c0cf30300c000c0f0303c033f3cc
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300f303fbc0fe300c8c3fdf0ff7c032cc3f7c03d0c3f7fff1cffc4fff1300f403fd
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 14126860477
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc73031003c40ff10cf30f3cc000c0f0300c033f3cc
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fcc032303fbc0fe00ff4c3fdfffc430fdcc3f7c3fd
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 15406860477
noncomputable def c2582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c4f0310ff30ffccfff3033cc3cf33f030000c0f0300c033f3cc
noncomputable def c2582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd00ff430fdcc3f4f0fd3ffc7fff103fc43ff1cffc4f03d
noncomputable def c2582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2582tll c2582tlr
noncomputable def c2582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffd3fff4cffdf3ff43ffd3cff7f3fdf0ff433fdccff40ffd
noncomputable def c2582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffcffffcffecc0ff30ff30ffbc3fe300c8c0fef03f8cffe
noncomputable def c2582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2582trl c2582trr
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2582t⟩
theorem c2582tll_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tll.values = true := by
  decide +kernel
theorem c2582tlr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tlr.values = true := by
  decide +kernel
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2582tll c2582tlr (by decide +kernel) c2582tll_closed c2582tlr_closed
theorem c2582trl_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582trl.values = true := by
  decide +kernel
theorem c2582trr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582trr.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2582trl c2582trr (by decide +kernel) c2582trl_closed c2582trr_closed
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 16686860477
noncomputable def c2583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x54006fb9d2a0e000de566b380037959ace0000a05ad6ef3b8642a0e0000a0400000032816b5afbee190056806f85c2b5afbee1916728000180000000006010728000180000a0001030ad6ef3b864
noncomputable def c2583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x84eafbef336b3abefbccd2b60fbef334ad6e7796c16b5b9de5b05ad83efbccd6b5b7de5b04056df796c12b5b7de5b05b098df7dadacd601bee740028df76a19d6637df6b4056e7796c1
noncomputable def c2583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282104486813) c2583tll c2583tlr
noncomputable def c2583trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x213a8df79eeacea000e6f9ad80df79ee2b60000e6fa1358000382acd60000e0a13a80039be9d679de7756759df79dd56c279de7756b3aef3bccd6b61bcef33613aef3bccd6c277de77540540000382
noncomputable def c2583trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c27bceeb9e759ef3bae76c26fbeeb9db09806fadf9d6601beb7e759befbae76c26000163e13ae7799eeaceb9de67bab3adf799ee6b617de67ba13adf799ee6b619de67ba759800058f
noncomputable def c2583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970655619566) c2583trl c2583trr
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745293462733) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xde76fbef3bcdf791bee01bc0018000), (unpackWindows 16 3 5 0xaceb09d6759b6136b6056c1ad695ad015b59ae13580a89ace541c0028000), c2583t⟩
theorem c2583tll_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tll.values = true := by
  decide +kernel
theorem c2583tlr_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tlr.values = true := by
  decide +kernel
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282104486813) c2583tll c2583tlr (by decide +kernel) c2583tll_closed c2583tlr_closed
theorem c2583trl_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583trl.values = true := by
  decide +kernel
theorem c2583trr_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583trr.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970655619566) c2583trl c2583trr (by decide +kernel) c2583trl_closed c2583trr_closed
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745293462733) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 23086860477
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc73031003c40ff10cf30f3cc000c0f0300c033f3cc
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fcc032303fbc0fe00ff4c3fdfffc430fdcc3f7c3fd
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 1294868477
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce033f03233f40320f38c3103c400c00c3c3030330f1
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 2574868477
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f403d30f70fd03c403130c7c3000c0c3030330f1
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cfce0f3b3ce003cff203383f203cb0f2cfcb0ce
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 7694868477
noncomputable def c2587tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00c30cc3c3300c030f030000c0c030f00c00330
noncomputable def c2587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c730310cc30f30cfcc3000f1
noncomputable def c2587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2587tll c2587tlr
noncomputable def c2587trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320c3f730fd300cbfcf10f3c73cf13f3c7303d
noncomputable def c2587trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cff0f3b000f0033c03cef03c8c0cef0338c3ce
noncomputable def c2587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2587trl c2587trr
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2587t⟩
theorem c2587tll_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tll.values = true := by
  decide +kernel
theorem c2587tlr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tlr.values = true := by
  decide +kernel
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2587tll c2587tlr (by decide +kernel) c2587tll_closed c2587tlr_closed
theorem c2587trl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587trl.values = true := by
  decide +kernel
theorem c2587trr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587trr.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2587trl c2587trr (by decide +kernel) c2587trl_closed c2587trr_closed
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 10254868477
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f133c7cf1f030c3100c3c3030300f1
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cfceff380cffcc83ce0ccb3323ccb3ce
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 14094868477
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce03fccfdc0c83ce30c40f100c3c3030330f1
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 15374868477
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3803fc33b03203383ce30f40f1c3c4c0c00c3c3030c4cfd
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 94868477
noncomputable def c2591tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c333f0ccf0fc0300cfc033c0f000fc0f030000c3c030303c0c3f0
noncomputable def c2591tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f103fc433f1ccfc4f3f1003c4f0f13cf33f3cccc0c7f0f1
noncomputable def c2591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2591tll c2591tlr
noncomputable def c2591trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf38c3cef0038c0cef033b30fd300cbfff1cffc4fff10c3f7c032
noncomputable def c2591trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff03ffc0c0f030fc0f3f03ccc0cf3033c00ff0030cc0ff303
noncomputable def c2591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c2591trl c2591trr
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2591t⟩
theorem c2591tll_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tll.values = true := by
  decide +kernel
theorem c2591tlr_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tlr.values = true := by
  decide +kernel
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2591tll c2591tlr (by decide +kernel) c2591tll_closed c2591tlr_closed
theorem c2591trl_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591trl.values = true := by
  decide +kernel
theorem c2591trr_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591trr.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c2591trl c2591trr (by decide +kernel) c2591trl_closed c2591trr_closed
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 222868477
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3d33f4ffd30c40f100c3c3030330f1
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3ce0c0f303033b0cec3c83f2cfc83ce
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 414868477
noncomputable def c2593tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x46f2000e510002c6cc40c00011b31c5000046cc18000000000601072800018076f20000600002800040c
noncomputable def c2593tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1511b329b1d4d814c764a5360531d936ed814c764a6f2000e510a8d814c76403b60531d9114d814c764
noncomputable def c2593tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2043464923460) c2593tlll c2593tllr
noncomputable def c2593tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b601c73676ed8000ca92a3601c736400059832812a0e0000a0400000032812a0e000e255d4a46cca6cdba91b329b114a46cca6c2a291b329b11b746cca6c76dd1b329b29b746cca6c03a91b329b294a46cca6c
noncomputable def c2593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953286764) c2593tll c2593tlr
noncomputable def c2593trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x452838db6c80ea0e36db2dba838db6c80070e36db2a6dc002b6c80540e36db22a2838db6c91b7000adb2de6400014380540071b1edbb6000e395d4d8071cd9a53601c73640ed80038e501500000e09db7000adb2
noncomputable def c2593trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa6f2002992d1bc800a64b76f2002992dd4d8e3663bdbb638d98ed14d8e3663ba53638d98eca8d8e3663b000a38d988c0000e3663b76dc01c6dba94a0e36db2001c01c6db91b70071b6ea6dc01c6db80ed8e3663b
noncomputable def c2593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2012743953842) c2593trl c2593trr
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1189035318489) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x71b00718d9800280018000), (unpackWindows 23 3 5 0x14a6dd4da29bdbb6076ca8dd37976f28de694a3a944529b7500ea1514a6dcedb91b7000e0150541c0028000), c2593t⟩
theorem c2593tlll_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tlll.values = true := by
  decide +kernel
theorem c2593tllr_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tllr.values = true := by
  decide +kernel
theorem c2593tll_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2043464923460) c2593tlll c2593tllr (by decide +kernel) c2593tlll_closed c2593tllr_closed
theorem c2593tlr_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tlr.values = true := by
  decide +kernel
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953286764) c2593tll c2593tlr (by decide +kernel) c2593tll_closed c2593tlr_closed
theorem c2593trl_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593trl.values = true := by
  decide +kernel
theorem c2593trr_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593trr.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2012743953842) c2593trl c2593trr (by decide +kernel) c2593trl_closed c2593trr_closed
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1189035318489) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 478868477
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e4c79500011955e54000000328100011920a04aa38003795000ac8caa80002d632aa0000000006014728000180000a0001430aa38000281
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa37c98ac0004ab191e0000c8c900c000563240300012abce08055006f91e000f19562f405500003820001263ce08000499191e
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1004849341) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x232ad632646437ca558c99100def9300018000), (unpackWindows 4 3 5 0x154551c0028000), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1004849341) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 542868477
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38df2ba1000f57cae84aa380037952a8e0000a040000003281000f2642e8407b806fac801eecabeb20002800050c00000000601472800018001eef932b0007bbeafac8
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x157c900c0028df262b0000cabe4780003eaf91e0001264100c0003e483820000f9320580550000382000e37d5f74003d5f57dd0000c820e08055006f91e
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016682461) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xabea37d64cad5f21be52641f57b2af00def9300018000), (unpackWindows 5 3 5 0xaa2a8e001c0028000), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016682461) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
