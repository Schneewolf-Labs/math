import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c500M : Machine 4 := unpackMachine4 8974703267
noncomputable def c500tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f033fc0c0f030f00cfc0333c0c0c03330c0cf3033c00000033000ccc03300c
noncomputable def c500tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc31f30c7f031cc0c4f031030c4c031f00c7f30cccc30f30c000c43031
noncomputable def c500tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c500tlll c500tllr
noncomputable def c500tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f10c3c4f331fccc730f10ccc4c331f0cc7fc31cf0c4fc3100cc73331
noncomputable def c500tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc32f30c8c03230cf7c33df00cbc03d330f7fcf1cf3c4fcf1300f7cc3d
noncomputable def c500tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c500tlrl c500tlrr
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c500tll c500tlr
noncomputable def c500trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c8fcf2f33c80cf2333c83cf23c3c830f2cc3c8c0f2f0cc800f2f03cbf0f2
noncomputable def c500trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cce3f33bccce03338ccce0f33b30ce3c33bc0ce00338c0ce0c33bf0ce
noncomputable def c500trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c500trll c500trlr
noncomputable def c500trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fc303cc00f0003f000ff003f33ce3cf3bc3ce00f38c3ce0cf3bf3ce
noncomputable def c500trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccff333c0ccf3033fc0cfc333fc30f0033f030ff303c030f30c3f00cf
noncomputable def c500trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c500trrl c500trrr
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c500t⟩
theorem c500tlll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlll.values = true := by
  decide +kernel
theorem c500tllr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tllr.values = true := by
  decide +kernel
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c500tlll c500tllr (by decide +kernel) c500tlll_closed c500tllr_closed
theorem c500tlrl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlrl.values = true := by
  decide +kernel
theorem c500tlrr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlrr.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c500tlrl c500tlrr (by decide +kernel) c500tlrl_closed c500tlrr_closed
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trll.values = true := by
  decide +kernel
theorem c500trlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trlr.values = true := by
  decide +kernel
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c500trll c500trlr (by decide +kernel) c500trll_closed c500trlr_closed
theorem c500trrl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trrl.values = true := by
  decide +kernel
theorem c500trrr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trrr.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c500trrl c500trrr (by decide +kernel) c500trrl_closed c500trrr_closed
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 14094703267
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc032003c803ce000c430f10000330000c030c03d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 15374703267
noncomputable def c502tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffcc000c73fccfcf303fcc3ff3033ccccf30300c000033000cc030f3cc
noncomputable def c502tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc4f3f130fc7c3f10cfc7f0f100fc730f10c0c430f13c3c703f1
noncomputable def c502tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c502tlll c502tllr
noncomputable def c502tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f7303dfffc4c03df00f43ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c502tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff40ffd30ff7c3fd0cff730fd00ff7c0fdc03f4c0fd0c3f703fd
noncomputable def c502tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c502tlrl c502tlrr
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c502tll c502tlr
noncomputable def c502trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc8cff2303cbc0f203fc8c032003c83ffd33ff7cffdcfff700f2
noncomputable def c502trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3bc3cef033803cec0f3800cec0338fff20ffcb3ff2fffc8c0ce
noncomputable def c502trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c502trll c502trlr
noncomputable def c502trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff38003f0ff3b3fce3ff3b0fce33f3bf3ceccf38f3ce03f3bcfce
noncomputable def c502trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcffff0ffc0fffc3ffc03ffc0ffcc0ff003ff00fff03fcc3ff
noncomputable def c502trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c502trrl c502trrr
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c502t⟩
theorem c502tlll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlll.values = true := by
  decide +kernel
theorem c502tllr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tllr.values = true := by
  decide +kernel
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c502tlll c502tllr (by decide +kernel) c502tlll_closed c502tllr_closed
theorem c502tlrl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlrl.values = true := by
  decide +kernel
theorem c502tlrr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlrr.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c502tlrl c502tlrr (by decide +kernel) c502tlrl_closed c502tlrr_closed
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trll.values = true := by
  decide +kernel
theorem c502trlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trlr.values = true := by
  decide +kernel
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c502trll c502trlr (by decide +kernel) c502trll_closed c502trlr_closed
theorem c502trrl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trrl.values = true := by
  decide +kernel
theorem c502trrr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trrr.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c502trrl c502trrr (by decide +kernel) c502trrl_closed c502trrr_closed
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 94703267
noncomputable def c503tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0030c03330033c00cc0000000c000cc0033c00
noncomputable def c503tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c00f00c3c0ccf00ccc03030330c0033033cc0
noncomputable def c503tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 192) c503tlll c503tllr
noncomputable def c503tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x31cfc3330cccf333330c0f0333c0c0cc303f0c
noncomputable def c503tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc7333103cc40331cc0c43c31cf0c43331
noncomputable def c503tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c503tlrl c503tlrr
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c503tll c503tlr
noncomputable def c503trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032330f4c33d33cf73cf10c3c730f10f3c4c03d
noncomputable def c503trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038ccf230fc8c0f230cc8cf32003c80cf2
noncomputable def c503trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c503trll c503trlr
noncomputable def c503trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30033333803ce30f38c0ce30c38cf0e003380cce
noncomputable def c503trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0c0f030fc0c33030f00f3c0300c0f3303
noncomputable def c503trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c503trrl c503trrr
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c503t⟩
theorem c503tlll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlll.values = true := by
  decide +kernel
theorem c503tllr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tllr.values = true := by
  decide +kernel
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 192) c503tlll c503tllr (by decide +kernel) c503tlll_closed c503tllr_closed
theorem c503tlrl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlrl.values = true := by
  decide +kernel
theorem c503tlrr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlrr.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c503tlrl c503tlrr (by decide +kernel) c503tlrl_closed c503tlrr_closed
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trll.values = true := by
  decide +kernel
theorem c503trlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trlr.values = true := by
  decide +kernel
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c503trll c503trlr (by decide +kernel) c503trll_closed c503trlr_closed
theorem c503trrl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trrl.values = true := by
  decide +kernel
theorem c503trrr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trrr.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c503trrl c503trrr (by decide +kernel) c503trrl_closed c503trrr_closed
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 222703267
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c0f033003800f200fc803ce300f400310c3c4300c0000330000c330c032
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 414703267
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c4300c0f0300031cf0033f000000330000300333c0
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333cc800f200f38c032300f4cc3d33cf4cc32
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 478703267
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c43c0c000c40c31cfc0333c0000033000cf000300c
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333cc800f200f38c032300f4cc3d33cf4cc32
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 542703267
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c0fc033f00ccf003c00000003000cc0033c00
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f43cf1000f400f10c3303ccc000c430f1
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2330c8cf32003c8c032330f4cf3d000c80c32
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c30030f00c03ce30038cc0e33c380003
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 606703267
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c43c0c000c430f1cfc0333c0000033000cf000300c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c03ce0000c0c03330c8cf32330f4cf3d300c800f2
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 734703267
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc03f30330c0cfc00ff003c300fc00ccc00f000000033000cf000f300
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c03d0c3c40cf10f3c43ccc0cf303c0cccf00300c0c3300031
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf32003c8cc32033f4c03230cc80f3d33cf4c33d330f43c3d0ccf400fd
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f3300f3830330f0cccf0e30338cc0e03fc8c00e30c38ccce
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 798703267
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce03ccc00f2300f4c03200f3830f10cfc4300c000033000000c43ff1
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 1054703267
noncomputable def c511tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc00030030c0cc3033300000033000cf0033f00
noncomputable def c511tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30330cccc303c0cccf00300ccc0333c0c
noncomputable def c511tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c511tlll c511tllr
noncomputable def c511tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x31333303ccccf33330cc00330c0cc0c3300ccc
noncomputable def c511tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4c03d330f43cf10c3c730f1033c73cf1
noncomputable def c511tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c511tlrl c511tlrr
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c511tll c511tlr
noncomputable def c511trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf2003c8c0f2033c8c33233cf4c032330c8cf32
noncomputable def c511trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3b0c0e33038c00e30fc8000ec00380c0e
noncomputable def c511trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c511trll c511trlr
noncomputable def c511trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccc3ce000cccf0e30c380f0ec3c3803ce
noncomputable def c511trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc3c33cc0cc0c33330cf3c33
noncomputable def c511trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c511trrl c511trrr
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c511t⟩
theorem c511tlll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlll.values = true := by
  decide +kernel
theorem c511tllr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tllr.values = true := by
  decide +kernel
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c511tlll c511tllr (by decide +kernel) c511tlll_closed c511tllr_closed
theorem c511tlrl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlrl.values = true := by
  decide +kernel
theorem c511tlrr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlrr.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c511tlrl c511tlrr (by decide +kernel) c511tlrl_closed c511tlrr_closed
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trll.values = true := by
  decide +kernel
theorem c511trlr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trlr.values = true := by
  decide +kernel
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c511trll c511trlr (by decide +kernel) c511trll_closed c511trlr_closed
theorem c511trrl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trrl.values = true := by
  decide +kernel
theorem c511trrr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trrr.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c511trrl c511trrr (by decide +kernel) c511trrl_closed c511trrr_closed
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 1118703267
noncomputable def c512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0333cc0ccf00300cccc033f00000033000cf00330c0
noncomputable def c512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf403f1300f4cc3d0c3c40cf10f33033cc000c43cf1
noncomputable def c512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c512tll c512tlr
noncomputable def c512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003800f200fc80ff2330c8c332003f40cfd300c8cf32
noncomputable def c512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330c0cc3c330ccccccce30c38cf0e3033803ce
noncomputable def c512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c512trl c512trr
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c512t⟩
theorem c512tll_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tll.values = true := by
  decide +kernel
theorem c512tlr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tlr.values = true := by
  decide +kernel
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c512tll c512tlr (by decide +kernel) c512tll_closed c512tlr_closed
theorem c512trl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trl.values = true := by
  decide +kernel
theorem c512trr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trr.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c512trl c512trr (by decide +kernel) c512trl_closed c512trr_closed
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 1182703267
noncomputable def c513tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330c0f030300ccc0333c0ccf3033f00cc3033c00000033000ccc0333c0
noncomputable def c513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3d300c8cc3dcf3c4c03d30cf430f1cc3c73ccccfc3330cc000c43cf1
noncomputable def c513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c513tll c513tlr
noncomputable def c513trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xce30338c30e30038cc0e33c380cf2333c800f230cc8cf32303c8c3f2
noncomputable def c513trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf333300ccc333303ccf30330f0ccc3ce3333803ce0c0cf3c33
noncomputable def c513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c513trl c513trr
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c513t⟩
theorem c513tll_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tll.values = true := by
  decide +kernel
theorem c513tlr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tlr.values = true := by
  decide +kernel
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c513tll c513tlr (by decide +kernel) c513tll_closed c513tlr_closed
theorem c513trl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513trl.values = true := by
  decide +kernel
theorem c513trr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513trr.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c513trl c513trr (by decide +kernel) c513trl_closed c513trr_closed
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 1246703267
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0f33003c803ce033cc30f1300f4300c000033000000c4c032
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 2606703267
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cc032003c803fe000c430f10000330000c030c03d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 7726703267
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe0c33cc03d300c800f200c3000310000330000c03030f1
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 14126703267
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f430f13c3c7f0f13c033f00c0000330000c0300031
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff3fe0c3fcf0ff00ff833fe300cbc032003c8f3fe
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 15406703267
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc43ff1fc0c430f1cc3c43fcc000c4300c0000330000cf30f031
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd03ff4c3fd0cff733fdcc3f4f0fd300f4f03d0c3f403fd
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c518tll c518tlr
noncomputable def c518trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f803fe0c3fb30fe3c3f800f203fc8fffd0fff73ffd300c8c0fe
noncomputable def c518trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffcffff30ff0cfff33ff3c0fff03f03ff8cffecc0fc30ff
noncomputable def c518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c518trl c518trr
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518trl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trl.values = true := by
  decide +kernel
theorem c518trr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trr.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c518trl c518trr (by decide +kernel) c518trl_closed c518trr_closed
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 21806703267
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffd00ff4c3fd300f40ff10ffc4c0fd0c3c43fcc000c4300c0000330000cf3033f1
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffc3fffcc3ff303f0c3fc33ff03ff803fe30ff80ff2300c800f2303f8cffe
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 23086703267
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcc032003c803fe000c430f10000330000c030c03d
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 126703267
noncomputable def c521tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10e70002d54777a015e0d3bde8057834021c015f530003800281400000000400f058000100769600004010ee8057834
noncomputable def c521tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1dd700576e9ebb4000aeb400380576c1439c015dba40780002badef5c000b5500040aedd6400000008a05ced0002bad
noncomputable def c521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2050578459988) c521tll c521tlr
noncomputable def c521trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1dde8aedeba0234015e6d80870aedeba43ba2bb7aebaed000058a00000114e08078000058a73b400016280000aedc9e
noncomputable def c521trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x87005576b777a0155d0fbde805574300102bcddac0005db94037760000ab7bbd80002ade43b4000ab790ee8055743
noncomputable def c521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114187476666) c521trl c521trr
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112163108585) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xae2bb40010000), (unpackWindows 13 3 5 0x77bd777a8777aed39da01e1deb9dd721ce021c00200038000), c521t⟩
theorem c521tll_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tll.values = true := by
  decide +kernel
theorem c521tlr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tlr.values = true := by
  decide +kernel
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2050578459988) c521tll c521tlr (by decide +kernel) c521tll_closed c521tlr_closed
theorem c521trl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trl.values = true := by
  decide +kernel
theorem c521trr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trr.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114187476666) c521trl c521trr (by decide +kernel) c521trl_closed c521trr_closed
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112163108585) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 190703267
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd00ff43ff10cfc40ff1300f43fcc000c4300c0000330000cf3030f1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc30ff0ccffe30ff80ffe0cf0c0ff2303f8c03203ff4cffd003c803fe
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 254703267
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cc032003c803fe000c430f10000330000c030c03d
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 446703267
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31030c73fc00c0303c0c03c033f00000033000cf00333c0
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0ccf32003c803fe33cf4c0320f3c4c03d330f4cc32
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 510703267
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3333ccccfc3030cccc330330cccc30300c000033000cc0303f0c
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf40f3dcf3c4c03d00cf730f1033c40f31cff3000310c3c43cf1
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf8c0fe33fc8c03e30cf8ccf200fc8c0f2300c800f2033c8c3f2
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf0f33c303f0f30c30f30ccffe00ff8c3fe0c30f3cc3
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 574703267
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d0c3c43ccc000c40cf10c03033c00ff0030c00000330000f30030cc
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30c0fc30c30ccf3e00ff80cc300cf803f2300f80f32300c80332003c8c33e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 638703267
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f10f3c4300c0f0300031cfc0333c0000033000cf0033fc0
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303f0c03fe0000c0c03330c8cf32330f4cf3d300c800f2
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 830703267
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd03fc4c03d3c3f43fcc000c4300c0000330000cf3030f1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff330ff8cffe0cfcc0ff2303f8c0320fff4fffd003c803fe
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 1086703267
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3333cccf33330cc0f33003cc0fc333fc00c0300fc00000330000ff0030cc
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f203cf73cf1300f4cf3d033c430f1cc3c4003133f333fcc03cc43cf1
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff8c3fe333f80cfec33f803fec03f8cf3e003f8cff200fc8c3f2300f8c0fe
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff303fcc33f3ccfcccff300fcc3cf3cf3cc30f3c3ff8cffecc3ccc3f3
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1150703267
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff430f103fc4c03d0cf303fcc0000330000c0300031
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff333ff833f303fcc03fe003c80ff2303f8c3fe
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 1214703267
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032000c430f1300f433cc0000330000c0303fcc
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff333ff833f303fccc3fe03fc8c0fe00ff80ffe
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 1278703267
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccc032003c803fe000c430f10000330000c030c03d
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 1911267
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f2c0f7032c3c8031c0c4c0c0000c00f03003d
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 65919267
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4031c0c403dc030c0c0000c000033c0c
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330ccf2c0c80f2c3cbcf2
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 129919267
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f7c0c0000c003030031
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fcf203cb0f233c80c3
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 197119267
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c00ec3c8cf2f3cb00e
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 200319267
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c00ec3c8cf2f3cb00e
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 203519267
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0300310000c003033031
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c00ec3c8cf2f3cb00e
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 206719267
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0300310000c003033031
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3003b00ec3c8cf2f3c8003
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 213119267
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30c30c000e300c800f2300380031000f730000000030000c030c03d
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 216319267
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc733310c0c7303100cc4330cccc30300c000033000cc0300031
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30f30c3303380cce33338ccf230038c0f2300c800f2033c800ce
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 222719267
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0f4032c0c8031c0c4c0c0000c00f03003d
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc03030f0c3000f003f3c800ec038c03
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 229119267
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ec3c8cf2f3cb03e
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 238719267
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0300310000c003033031
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200f8c03
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 245119267
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dccc33300c0cc300031cf3000cc00f30030c0000033000cc300300c
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30f3cc3cc30cc33e0c30c0cc3300f80cf2333c800f230cf4c032303c8033e
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 248319267
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc430f10cfc40ff10cf303fcc0000330000c0300031
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30cc3fe03ff8cffe300f8c0fe300c800f203fc803fe
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 251519267
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ec3c8cf2f3cb03e
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 254719267
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ec3c8cf2f3cb03e
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1537919267
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f330fcc3003c0c3c3c8cf2f3cb0c3
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 4097919267
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0300310000c003033031
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f330fcc3003c0c3c3c8cf2f3cb0c3
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 7937919267
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c00c3300c800f20c30c0031000f730000000030000c030c03d
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 10497919267
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc00fc000cc0333003c0003c00000003000cc0033c00
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f4303d030f4cc3d000c4003dcc300300c0f030c03d
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c83c3200cc8c3320c0c80c3230cf40032300c8cc32
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc0f00c3cc30f0003cc00f0c30c0cc30f30c0c0f
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 20737919267
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dccc33300c0cc300031cf3000cc00f30030c0000033000cc300300c
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33fcf30c0cc30f30cc03f0c30c0cf2333c800f230cf4c032303cb30c3
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 23297919267
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3c3c8cf2f3cb0c3
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 385919267
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3300f4c032003c8030c0000330000c0300031
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 449919267
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf4003100cc4c03dcc030330c0000330000c033330c
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f30c30330c3cc3033c8ccf2300c800f2303c830c3
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 517119267
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30c0cc33330c30c30030cc0c33c30c0c030c0c0f030000c0000033000c0303300c
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f2300f4f331fccc7c03d0ccc4c331f0cc40331000c70031c0cc73331
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e30c3bc30e00c38fcf2ff3cb030e0f3c8ccf2f33c80cf2303cbc0f2c33cb3cf2
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c30ff0c30c30cfcceff33b30c30f338cccef33380cce3cc3bf30ec333b3cce
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 520319267
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c40031c00c400f1cc03030cc0000330000c03330cc
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c030e30c3830c300fc8c3f2300c800f2303c8c00e
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 523519267
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3300c800f200c3800310000330000c030c03d
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 526719267
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc30030c30c3003c8c03200cc8030e300f4300c000c430c00000330000f300033d
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 533119267
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc73cc00c0303c0ccf00333000000330000300330c0
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3003c8030e0c30ccc32330f4c33d300c8c332
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 536319267
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4300c0f0300031ccc0330c0000033000cf0033cc0
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3003c8030e0c30ccc32330f4c33d300c8c332
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 539519267
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f40c3d0f0333cc00c0300031cc30333000c3033c000000330000cc003cc0
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30f30c00c3003c8030e0c30ccc3200cc8c03200cf4c33d030c8c332
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 542719267
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03d000c4003d0c0303cc0cf3003c0c0c3033c00ccc0330000000030000f00330c0
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c3cc30030c030e0300c30c330cc8cc3200cc8003200cf4c33d300c800f2
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 549119267
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c0cc3003c8c03200cc8033e300f4300c000c430c00000330000f300033d
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 555519267
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c8c03df00f4c0323c033f00c0000330000c0300031
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30ff33e0c30cf0c300cf8333e0c3c8f0f2fc3c8f33e
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 558719267
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3300c800f200cf800310000330000c030c03d
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 565119267
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d000c4330cccc3003310c0303cc0cf30030c000003300003303300c
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c330cf830c30330c0cf2333c800f2300c80332303c8033e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 568319267
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc43ff10f3c430f1033c433f10ff303ccc0cf30300c0000330000c3300031
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff830c330ff8ccfe00ff80ffe30cf8c03e00cf803f2300c800f203fc8c0fe
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
