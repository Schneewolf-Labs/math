import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c775M : Machine 4 := unpackMachine4 3457495577
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c4ccf1003c7c331f3cc4c0f1f00c4ff3000cf0fc30000c0f0303ccc3cc31
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdf3337cf0df3037c30df0334cff1f3fc7c3f100fc4c3f103fc7c00d
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc30f33ff080fc20ff0803330cf08fcc200f08f0c2f0f37cfcd03308f3c2
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0fc3cff0f3f33c330f3cc3cf00f0cfcc3ff33f03c0f0f
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 3457495597
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c433c3cf3f3c0cc0f3000c0c30f0c3f30
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33430dcc340cdcfc400d03c70f10fc700d
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cffc20ccc0f3f3083c2f3373cd3308fc2
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033cccff33cf0f303fc0f0c3ff0f
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 3457535277
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cf03ccc33f33c0cc3033cc0cff0333000bc03df03f7300c000c33030003c403c2
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 3457535337
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33c0f330cfcc30fdf00f7c0fd00f08f00c0c033300c000300030cc0c0f030f003000f1
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 3457535477
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc30803c2f03f4f0020c30800f1c03c7303c000c33030300c7c03d
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33f300f00c3fc30f0cfcff3f303cccff33ffccc300f
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 3457535537
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffcf3ff03ffc3cff3c3fcccff00ffcf03f0fff0cc0f0f3f0000c3303003fc330fc
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3c33cf3cf0cfcc0fc203ccc3ff30fff7c3fdf3ff7c03d003c40ff1f03f403c2
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 3457575237
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33c33c03c2f00f433fd03ccc03cc03f30000c000c0f0f00033000f1
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 3457575257
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ff00f303f000c0cf0f3c0ff0
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f43f1c0c40f1c3c73f1
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c782tll c782tlr
noncomputable def c782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff083c23f08cc2cff4ffdfff7cc2
noncomputable def c782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trl.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trr.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 3457575297
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff7c3fd003f40ff1f00f7c0fd03f300ff03ffc003f0000c0f0f03cfc000f1
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cf0ffccf0cf3cf3c0fc203ccc3ffd03ff7cffd00f0833f3
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 3457575337
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff00030c0cf3c03f000c033033c0ff0
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc733103c70f13f33fcc3c33f0c0f33031
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bffd330bcc20ff73fdc0f733dc3f4ffd
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 3457575357
noncomputable def c785tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f33ff00330cccf3c03f000c00f033c0ff0
noncomputable def c785tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43f1cfc703dccc40f1ff330310cc70f1
noncomputable def c785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c785tll c785tlr
noncomputable def c785trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc20f0bffd0308cc20ff73fd3cf7f3dc3f4ffd
noncomputable def c785trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c785trl c785trr
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tll_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tll.values = true := by
  decide +kernel
theorem c785tlr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tlr.values = true := by
  decide +kernel
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c785tll c785tlr (by decide +kernel) c785tll_closed c785tlr_closed
theorem c785trl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trl.values = true := by
  decide +kernel
theorem c785trr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trr.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c785trl c785trr (by decide +kernel) c785trl_closed c785trr_closed
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 3457575397
noncomputable def c786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ff00f303f000c0cf0f3c0ff0
noncomputable def c786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703dc3f43f1c0c40f1c3c73f1
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c786tll c786tlr
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30f3fcfc0f3c3c3333f0bfc2f308ffdfff4cc20f08cf3
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tll.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tlr.values = true := by
  decide +kernel
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 3457575437
noncomputable def c787tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3ff0f0f0cfcf3c03f000c3c3033c0ff0
noncomputable def c787tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0fc73f1c0f40f13ff3ffcc0c70f1
noncomputable def c787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c787tll c787tlr
noncomputable def c787trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2330bcc20f08ffdf3f43fdcff7ffd
noncomputable def c787trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c787trl c787trr
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tll_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tll.values = true := by
  decide +kernel
theorem c787tlr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tlr.values = true := by
  decide +kernel
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c787tll c787tlr (by decide +kernel) c787tll_closed c787tlr_closed
theorem c787trl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787trl.values = true := by
  decide +kernel
theorem c787trr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787trr.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c787trl c787trr (by decide +kernel) c787trl_closed c787trr_closed
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 3457575457
noncomputable def c788tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffc03fc3ff03f000c0cf0f3c0ff0
noncomputable def c788tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f73f103c70f10fc703d
noncomputable def c788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c788tll c788tlr
noncomputable def c788trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff083c23f08cc2cff4ffdfff7cc2
noncomputable def c788trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c788trl c788trr
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788tll_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tll.values = true := by
  decide +kernel
theorem c788tlr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tlr.values = true := by
  decide +kernel
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c788tll c788tlr (by decide +kernel) c788tll_closed c788tlr_closed
theorem c788trl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788trl.values = true := by
  decide +kernel
theorem c788trr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788trr.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c788trl c788trr (by decide +kernel) c788trl_closed c788trr_closed
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 3457575497
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffc03fc3ff03f000c0cf0f3c0ff0
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff73f103c70f10fc703d
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cffc20ccc3c2fff4cc2f308fc2
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 3457575537
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3ff00ff03f000c0cf0f3c0ff0
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703dc3f43f1c0c40f1c3c73f1
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c790tll c790tlr
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30f3fcfc0f3c3c3333f0bfc2f308ffdfff4cc20f08cf3
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 3457575557
noncomputable def c791tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3ff00ff03f000c0cf0f3c0ff0
noncomputable def c791tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703dc3f43f1c0c40f1c3c73f1
noncomputable def c791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c791tll c791tlr
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30f3fcfc0f3c3c3333f0bfc2f308ffdfff4cc20f08cf3
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tll_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tll.values = true := by
  decide +kernel
theorem c791tlr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tlr.values = true := by
  decide +kernel
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c791tll c791tlr (by decide +kernel) c791tll_closed c791tlr_closed
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 3457575577
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff7c03df03f7c3fd3ffc00ffc000c0f0f03cfc000f1
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0ffccf0cf3cf3c0f330fff403c203f0833f3
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 3457575597
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffc03fc3ff03f000c0cf0f3c0ff0
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff73f103c70f10fc703d
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0833333cc3c2fff4cc2f308fc2
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0ff03c30f3c3cccf
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 4740647217
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00e03ccfc3c23cf0bf3c2f03c403c2000c30030003c4c3c2
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33cff0fffc3cf0cf3cfcff3f33fccfff330cfcc3f0f
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 4743847217
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33c33f3fc03c0f333cccff333fc3ccf03300f0bc00ef00080030c00c400f1f030bf033
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 4756663217
noncomputable def c796tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1003433103c70f13cc3f3000c0c30f0c0031
noncomputable def c796tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c20f0b002cc080c2c334ccd0c3730d0337ccd
noncomputable def c796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c796tll c796tlr
noncomputable def c796trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333cccc33f0cc333cc3b0ce3f0bfc2c03b3ce
noncomputable def c796trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3f30f3c3ff0fffcfc0f33cfcf33fcc30f
noncomputable def c796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c796trl c796trr
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c796t⟩
theorem c796tll_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tll.values = true := by
  decide +kernel
theorem c796tlr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tlr.values = true := by
  decide +kernel
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c796tll c796tlr (by decide +kernel) c796tll_closed c796tlr_closed
theorem c796trl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796trl.values = true := by
  decide +kernel
theorem c796trr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796trr.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c796trl c796trr (by decide +kernel) c796trl_closed c796trr_closed
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 4756671217
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03b3c2003b0c2c00b3020f08ccd03c40cd3cc003030c3c30fcc3ccd
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fff3f3ccff3f03ff330cccf3330cf30ec33b3cef0cccf3
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 4756679217
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f103370cd3cc3f3000c0c30f0c00f1
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ecc3b3c23f0bfc2030b0c2c008302cc083c2
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf3333ccff3330cfc33cf38033c0cc333
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccff03c30fffcc00fc03f30f
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 4756703217
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303433103c400d3cc3f3000c0c30f0c0031
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2f337002cc080cd0c34f0dfc34ccd
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c799tll c799tlr
noncomputable def c799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cf38c33f0cf30e0f0b3c2c03b0ce
noncomputable def c799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cff3fccccf3f3cfff3
noncomputable def c799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c799trl c799trr
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799trl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trl.values = true := by
  decide +kernel
theorem c799trr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trr.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c799trl c799trr (by decide +kernel) c799trl_closed c799trr_closed
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 4756711217
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cff3038030e03ccc30cd00f080c30000c0f030003c7c00e
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0xf0c0), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 4756719217
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10334f3000c0c30f0c3f30
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b3c2c03b0c2c00b30203083c2
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c801tll c801tlr
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30fffcfc0f3c3fcf3fccccf30ccf3ce30cfc333cccff3
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 4756759217
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3b3c2c03b0c2c00b3020f08cfd03c40fd3cc003030c3c30fcc3cfd
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0fffccc0f3c3fcf3fccccf30ccf3ce30cfc333cccff3
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 4756783217
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc4f3000c0c30f0c3f30
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b302c30bffdf3f43fd3ff7002
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfc330ccf3cec03b30ec338c33
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff333cfcf33fcfc0f
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 4756791217
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f33c33f33c33c03cef303bcf0e03ccc03c2033c430fd03cc000303c0c0fc30003c7c00e
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 4756799217
noncomputable def c805tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfcc00f103f433000c0c30f0c0f30
noncomputable def c805tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec03b30e03383c2c00b302c30b3c2
noncomputable def c805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c805tll c805tlr
noncomputable def c805trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccccf3f3cc333cf38c33f0ccf33
noncomputable def c805trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c805trl c805trr
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tll_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tll.values = true := by
  decide +kernel
theorem c805tlr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tlr.values = true := by
  decide +kernel
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c805tll c805tlr (by decide +kernel) c805tll_closed c805tlr_closed
theorem c805trl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805trl.values = true := by
  decide +kernel
theorem c805trr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805trr.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c805trl c805trr (by decide +kernel) c805trl_closed c805trr_closed
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 4759895217
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cff303830ce03ccc030d00f08f031000c00c30003c7c00e
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0xf0c0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 4759975217
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf303bc30e03f08033d00f0bc00e003c4f3313fcc4f031000c00cf03f0c403f1
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0cfcc3ff33f33fc3cef3f3bcccef033830ce0f3380f33
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249614) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249614) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 4772663217
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cfc03e3c0cf03c2c030803c2f0f0bc002c0037c0cd003c40030cc0c00031c03c400c2
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf3c03cf0cfccfcf30f30cfcff3f3ffccfcf333fccc0f33c0ccfc333c3ccc30f3
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 4772671217
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f08003ef033403c2c0f0b00f1003373030000c03030003c700cd
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c33f3ccfcff3f3f3cccff33f00f80f33c3ccfff33
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 4772679217
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300330c0cfc03ec0f0bc3c2000cfc0cd0000800f1000c33030c03c403c2
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cfccfcff3f3c003cff33ffccf0f33fc0cc0f33f3ccc33f3
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 4772711217
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cc03c23cc0bf302f00fbc00230c0800f1000c33030f0337c302
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff03cf0cffc03c3c0f3f03c0f33fc3ccf3333f0cffc33fcccc33f3
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3f00), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 4772719217
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33c33f3fc03c0f333cccff333fc3ccf03300f0bc03ef03340030cc0c000f1f000bf033
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 4772751217
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdf03f430fdcc3f7f030000c330303c0c000f1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c0f330cfccf03e00f0bc03ecc0fbf03e
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 4772759217
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cf0cfcf300ffc0cf30333c0cc0f33f00f8c00200f0800f1000c33030f03f43033
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 4772791217
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03e03ccfc3c23cf0bf3c2f03f403c2000c33030003c4c3c2
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33cff0fffc3cf0cf3cfcff3f33fccfff330cfcc3f0f
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 4772799217
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0cfccf3f3fcfcc03c2f00f800f1000c33030f03f40f33
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 4788663217
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3fc3ff000c0cf0f3c0031
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0c20f0b3c2ff370020f373cd3f340c2
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3333ccff3330cfc33c0fb0fecff8333
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33c30f3fcfff3f03f30f
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 4788671217
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30020f08fcd0fc43cdff34ff0ffc3cf000c0cf00fc00f1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf33ccff3f03cc33f0cc3fe03fb0fecff8333
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 4788679217
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff033fc0c3f0000c0c0f03c3c0f3f0
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f803c203f0833cd0cfc40ff10ffc43fcd
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c819tll c819tlr
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf33f3cf0cf0ffccc0cf30f3c0f33c3ffbcffef0ffb00fef03fb03fe03ff833f3
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 4788703217
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303433103c400d3fc3ff000c0cf0f3c0031
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2ff37002cc083cd0c34f0dfc34fcd
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cff8c33f0cf33e0f0b3c2c0fb0fe
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cff3fccccf3f3cfff3
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 4788711217
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc2f00f83fcd00fc433cd00f08f3f03ffc00cf0000c0f0f03f3c000f1
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0ffccf0cf3f33fcffe03ccfccfef3cfbc0fef0ff833f3
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 4788719217
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fb3c2c0fb0c2c0080c20f08fcd03c43cd3fc003033c3cf0ffc3fcd
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0c3fff3f03cf0ff3cff3333cc33330cfc333cccff3
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 4788759217
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b03e3ff7ffdc00bff003c7cf000c0cf03fc03fd
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf0ccccf3cff8c33f0ccff3
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 4788783217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0083f10ff4ffd3fc3ff000c0cf0f3c00f1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3ccf33fcfc0f30cfc33c0fb0fecff8333
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 4788791217
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c203f080ff10cff43ffd03fc0fff0000c0f0f03cfc000f1
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c3ff33c33cf3cff3ff80f33f03fbc3fe03ff833f3
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 4788799217
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe0f0b03efff43fd3ff700203c4ff0ffc3cf000c0cf00fc03f1
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf0fcc33333ccc330ffb3fef0ccff3
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 4791895217
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fbcf3e3ffc40fcd00f080cf13f3c400f1000c00f303c3c4f3f1
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0ffccf0cf3f33c3ffe03ccc33fef33fbc3fef3ff833f3
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 4791975217
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc2f00f8fff103ff403c23c3c4f3f1000c00ff0003c40ff1
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c3ff33c33cf3cf0fff80f33f0ff833fef3ff833f3
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 8580647237
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c03303cccfc000c00c3030c3c0c0c
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3fcfc0ff33c3333fc43c20f38cf3
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 8587047237
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce0000803c20003800f1000c0c0f00cc3033f1
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c0f330cfccf03303f3800330c0cff033
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 8590247237
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc4c0c3c300f1ccc30f000c30300cc33f0
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cf3fcfc0f0f3833333cff0f
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 8596647237
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c0c3c300f1ccc30f000c30300cc33f0
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf30f083ce0cccff3
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 8599847237
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f0c0cc40f1c3c33f000c3030ccc0c0c
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf303083c20f38ff3
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 8603047237
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c0c3c33f0cc3c33f000c3030ccc0c0c
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0f0800e3038002f3c4ff1ffc4302
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300ccc33f0ccfce3c3bf0e0f3bfce
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cff3fccccf3f3cfff3
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 8606247237
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4f0c03c73f000c3030c3c0c0c
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf30f083ce0cccff3
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 8612647237
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cc0cf30f30cfcc30c0ccc0030330c000c0c0f0f03c3330c
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c230f08f3f1fcfc403c2c03c433f13cf33f3cc003c733f1
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3333cccfffeffff80f33f3ff83ffe03ffb0ffe33ffb3ffe
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33cf3f3fcfccf0cfffccc33f30fccf3f333fccf33f3
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 8619047237
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff133c7f0c03c7cf1f03000c30330f000c3030cfc0f0c
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf303ccf33fcfc0ffff83fe3ff8cfe0f0bc3ef3f8333
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 8622247237
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4c0c0c30f0cc3c03f000c303003c33f0
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf0ccccf33fc43c20ff8ff3
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 8628647237
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13030f0c03c43f000c3030c3c33f0
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3fcfc0ff33c3333fc43c20ff8cf3
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 8631847237
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13c300f133c73f000c3030c3c0c0c
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf30f083fe0cccff3
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 8635047237
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4f0c03c73f000c3030c3c0c0c
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf30f083fe0cccff3
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 8638247237
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c43f10c30f0c03c43f0cfc00f000c3030c3c0c0c
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf33cc3f30f083fe0cccff3
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 8577447257
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c70f1cfc703100c0c0c3c33331
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0c3ff0ff33cff33f0833333cfc0f
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 8577447337
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c0f10f08c0c00c000c3c30333
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 8577455357
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f080f10034c0c00c03303c30333
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 8577463357
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c0c203c400d00c40303030f0c0cc43c2
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 8577471357
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc083c2c00bc0d00083020037f0c03c7c0c00c0c0c3c30c0d
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333cc33330cfc333ccfcf3
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 8577479357
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c0d00f0800f1000c0300c0cc30000d
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c33f33c03c0f333c0cff03300ccc30f3
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 8577495357
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c00d0f08f0c00c0c0c03c4333
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 8577503357
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f03080f10034f0c00c0c0c00c43c2
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 8577519357
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08033f03400d30340c200c4f0cfc30c0c00c000cf0300f1
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c00f303ff0f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 8577535357
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c0fd03c403d303003030c0f303c303c2
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 8577551357
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c00f33ccff3f03c3c23008f0203c40303030f0c00f4333
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 8577559357
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c230cc03d30f7c3d3c33f0c00c0c0cf0300f1
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf30cccf33fcccff3
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 8577575357
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f00f40f10fc4c0c00c00f03c303c2
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 8577583357
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c03d0f08f0c00c0c0c03c4333
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 8577591357
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f0803d0308f0c00c0c0c03c4333
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 8577599357
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c403d0308f0c00c000c3030031
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f03cccf33fcfc0f
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 8580647377
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f00380f10f08c0c00c03303c30333
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 8583847377
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c3c203c40c200c40303030f0c0cc400e
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 8587047377
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e0f08302cc0800e000bf0c03c7c0c00c0c0c3c33002
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333cc33330cfc333ccfcf3
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 8590247377
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc000e0303800f1000c0300c0cc3003c2
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c33f33c03c0f333c0cff03300ccc30f3
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 8596647377
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c3c20038f0c00c0c0c03c4333
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 8599847377
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0f080f10308f0c00c0c0c00c400e
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 8603047377
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0380330f0800e303bf0c03c7c0c00c0c0c3c30002
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3ccf3f3ccf33f0cc333fcccff3
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 8606247377
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc3330383c2003bc0e03c4f0cfc30c0c00c000cf030002
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f003cc0ffc3fcf33fcff330cccf3333cfff3
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 8619047377
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c00f33ccff3f03c03e3c083c203c40303030f0c3008333
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 8622247377
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e30cc3c200f8c3e3c33f0c00c0c0cf0300f1
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf30cccf33fcccff3
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 8628647377
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0f080f10fc4c0c00c00f03c3003e
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 8631847377
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c3c200f8f0c00c0c0c03c4333
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 8635047377
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f00f80c20f08f0c00c0c0c03c4333
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 8638247377
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfc3e00cc03e00083c230fbf0c0c30f0c30300300cc000cf0300f1
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3cccff33ff0ff03cf0f033fff3f3ccff303cc3333ccff3333ccc0f
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 8577447397
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcc00ffc3c3c20cccf0c00c0c0c03c4cf3
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 8577463437
noncomputable def c874tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40031c00c4f33c0ccf3333cfccf0f03c0c0f3303c3c3c000303c0c3f030fc3c3f03c
noncomputable def c874tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3030800c2c0308f3cd0cf3733cdfcf34f0cd0c33730cd30337000d30037c00df0337f0cd
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c874tll c874tlr
noncomputable def c874trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ccf0f3333ccff333cccccf33303ccfc333c0cccc333f0f0803c2c0f08c3c200ccc3333
noncomputable def c874trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cffc03cf0cffcfcf33f33cfccf00ffc3cf30f33c3cfff33cfcccff330c3cc33f3
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c874t⟩
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tll.values = true := by
  decide +kernel
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlr.values = true := by
  decide +kernel
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trl.values = true := by
  decide +kernel
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trr.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 8577479437
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f340f130f0f3c0337f30f3c3c3000c0c303cc3ff0
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cfff3f0cfcc3ff0ff33f00ff03cff30ccccf3003c30f
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 8577495437
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cff3f03ff0f0f0833333343cd3f34cf3
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 8577503437
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf33f340c20f08ff3
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 8577519437
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0c3ff0ff33cff30f0833333cfc0f
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 8577575437
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f0c3cf0f3cf000c3c30ffc0f3c
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf33ccff3f03fffd0f0bcfd03c4cfd3ff4333
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 8577583437
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf00f10fc7ff000c3c30f3c0c3c
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf33ff43c20cccff3
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 8577599437
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3c3cf00f1fcc3cf000c3c300cc3ff0
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3cff30f0833333cfc0f
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 8596647457
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf10cf0f3c00c033030f3c31
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cff3f03ff0f3f383330f08cce0f38cf3
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 8603047457
noncomputable def c883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f3c00c0c3cf0f3f3c
noncomputable def c883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38c0e00083c2003bc0e
noncomputable def c883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c883tll c883tlr
noncomputable def c883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfc330ccc033f338fceff38c33
noncomputable def c883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff333cfcf33fcfc0f
noncomputable def c883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c883trl c883trr
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883tll_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tll.values = true := by
  decide +kernel
theorem c883tlr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tlr.values = true := by
  decide +kernel
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c883tll c883tlr (by decide +kernel) c883tll_closed c883tlr_closed
theorem c883trl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883trl.values = true := by
  decide +kernel
theorem c883trr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883trr.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c883trl c883trr (by decide +kernel) c883trl_closed c883trr_closed
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 8606247457
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c7cf1ffc7c3100c0c3c3cf3f31
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0c3ff0ff33cff33f3833333cfc0f
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 8619047457
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020f0bcf1f0c40f1ffc4f3cfcf0c3c00c003cf0f0c31
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cc0f33ccff3f03cffefff8cfef0f80fef3f8333
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 8635047457
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bcf1ffc7c3100c0c3c3cf00f1
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf30ff8ffe0cccff3
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c887M : Machine 4 := unpackMachine4 8638247457
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f1f3c7ff13cf3c3100c033030f3f31
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3cff33ff833333cfc0f
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 8577447477
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc20f0bc023c0bf023cf00f100c003c30f0c02
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0ccccf33fcfc0f
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 8577447537
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0fc40fc03c4c3c00c03f03cf03c2
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 8577455557
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0334f3c03c4c3c00c003c0cf03c2
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 8577463557
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c43f1003403100c0c3c3cf0331
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf303083c20cccff3
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 8577479557
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03cff3003c30f0ccc0cd0f08f3c00c0c3c03c4cf3
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 8577495557
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f080f10334c3c00c03303cf0333
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 8577503557
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f03080f10334f3c00c0c3c0cc43c2
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 8577519557
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c0cd0f08f3c00c0c3c03c4333
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 8577535557
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c0fd0f08f3c00c0c3c03c4333
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 8577559557
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f3fccc0f3c3c33303f43c23cf003000f0c3c03c4cf3
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 8577575557
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f03f40f10fc4c3c00c03f03cf03c2
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 8577583557
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f083f103f4f3c00c0c3c03c4333
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 8577591557
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c0fd0f08f3c00c0c3c03c4333
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 8577599557
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0fd0f08f3c00c0c3c0cf00f1
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0fccff3f03cccf
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 8580647577
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c3c203c40c20cf003000f0c3c3cf00ce
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 8587047577
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33803c200038030e003c40002000c0303c0ccf000c2
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33c30f30cfccf00ffc0cc0333000cc30333c0cc0f33
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 8590247577
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03cff3003c30f0ccc3c20338f3c00c0c3c03c4cf3
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 8596647577
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f03380f10f08c3c00c03303cf0333
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 8599847577
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0f080f10308f3c00c0c3c0cc40ce
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 8603047577
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x338f0efc3bc0e0038c0e0c3830203c40023cf003030f3c3cfcf03c2
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfffcfcf33fcfc0ffccc3333cccc33f338033f0cccf3
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 8606247577
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c3c20338f3c00c0c3c03c4333
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 8612647577
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c3c203f8f3c00c0c3c03c4333
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 8619047577
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2ff0bf02030bcc23cf00f100c003c30f3c02
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f33ccff33cf80fe0cccc0f
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 8622247577
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f80c20f08f3c00c003c30f00f1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f33ccff3303cf0f
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 8628647577
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0f080f10fc4c3c00c03f03cf00fe
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 8631847577
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f03f83f10f08f3c00c0c3c03c4333
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 8635047577
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c3c203f8f3c00c0c3c03c4333
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 8638247577
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303083c203f8f3c00c0c3c0cf00f1
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0fccff3f03cccf
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 8577447597
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcffc3cff3f03c0cf0ccc0f10f08c3c00c03303cf0cf3
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 9876655217
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340f133c4ff1ccc30f000c30300cc33f0
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf30f083ce0cccff3
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 9908655217
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43f000c3030c3c33f0
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3fcfc0ff33c3333c343c20ff8cf3
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 9911855217
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33c43f13fc73f000c3030c3c00f1
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf30f083fe0cccff3
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 9857463217
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b3f13034f0dccc40f100c0031c0c70f1
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c30ffc3fccf33ccff30f08fc20ccfc0f
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 9857495237
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f08c0d3c3400c00c033003c4333
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 9857495257
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c0c23034f0d0cc4030003003103c43c2
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 9857495277
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc083c2c00bf0d0008302f0340f13034c0c00c000cf030f0d
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333cc33330cfc333ccfcf3
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 9857495297
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc330d00f0800f1000c0000c03030300d
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c33f33c03c0f333c0cff03300ccc30f3
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 9857495337
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cf0d0f080f100c000c3034333
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 9857495357
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0308c0d3c3403100c000c03c43c2
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 9857495397
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08033fc37c0d3c340c2003403103c4c0c00c000cf030c0d
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c00f303ff0f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 9857495437
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13034f3000c0c300cc003c
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cff30f0833333cfc0f
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 9857495477
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23c34c023c080f100c003c00c4c0d
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c00f0ccccf33fcfc0f
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 9857495497
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c230cfc0d3c37f0df0f00f100c003c30f0c0d
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf30cccf33fcccff3
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 9857495537
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f3c343f1303403c00c00f003c43c2
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 9857495557
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cf0d0f080f100c003c3034333
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 9857495577
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f08f0d03080f100c003c3034333
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 9857495597
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0d0f0800d00c003c03c4c0d
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f33ccff3303cf0f
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 9857503217
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0308c0d3c340f100c003100343c2
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 9860711217
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0038f0d0f080f100c03303034333
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 9876711217
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c3c20038c0d00c00f13c34333
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 9892711217
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083cd3f37fcd0334ccdf034f0dfc37ccd
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc03330cfc330cf8f3e00f8c3ef0fbf3e
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cff3fccccf3f3cfff3
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 9908711217
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0f08c0d3c340f100c00f00fc403e
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 9857519217
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf003ccf33fcfc0f0f08f0d03080f100c00313034333
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 9857535337
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3fcfc0ffc3c3c20ccccfd30f4f3d3ff4cf3
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 9857535397
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf403103c7ccc3c33f0cff30c0cf3c3ff03cc003030c3c30fcc3c0c
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f003cc0f3c3ccf30f083333ff4f3d03f4cfd0308ff3
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 9857535537
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3ff0f0f3cf000c3c300fc0cfc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3ccf33fcfc0f3ff43c230f4f3d33f4333
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 9857535597
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f433103c4ffc33f3cfcfff3c3c3fc3ff033c0030f0c3f30f3c3f3c
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03ff0ff33ccf30f083333ff4f3d33f43fd0308ff3
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 9857551217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30bcc2f008f02fc08c3d3cf40f100c003100f4c02
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f3fcc00fff0833333ccc0f
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 9857575237
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10c300cc03c43f000c033003c000c
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf33cf43c20cccff3
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 9857575257
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403d30f40f100c00f003303f1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cff30f0833333cfc0f
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 9857575297
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08f3d03080f100c00cc00c4c3d
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f33ccff3003c30f
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 9857575337
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f08c3d3cf40cc00c033003c4333
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 9857575357
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0308c3d3cf433100c00cc03c43c2
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 9857575397
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cf3d0f080f100c00cc30f4333
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 9857575437
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0ffff7cfd3ff7f3df0f4f3d33f43c2
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 9857575457
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cf3d0f080f100c00fc30f4333
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 9857575497
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c200f4c3d3cf40f100c00f003f03f1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f33ccff3303cf0f
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 9857575537
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f3cf43f130f40fc00c03f003c43c2
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 9857575557
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f08c3d3cf40f100c00fc0fc4333
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 9857575577
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cf3d0f080f100c00fc30f4333
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 9857575597
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c230f433d3cf40f100c00f003f03f1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc0f33cc3f33fcff0f
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 9857583217
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f08f3d03f43f100c00f130f4333
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 9876791217
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0338f3d0f080f100c033030f4333
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 9908791217
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f0f08c3d3cf40f100c03f00fc40fe
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 9857599217
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf033fccff03ccf33fcff0f0f08f3d03080f100c033130f4333
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 11140647337
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc40cc0f300f1ccc30f000c30300cc33f0
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf33038f0e0f38ff3
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 11140647537
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43fc03c4cf10fc33f000c3030c3c00fc
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cff3f03fccf0f383330f08c0e3c38cf3
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 11156647237
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f3c383c2303800c00c033003c4333
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 11156647257
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03cc0e03083c20cc4030003003103c4f0e
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 11156647277
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3bf0e303b3020f0bc0ec0080f10008c0c00c000cf030302
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333cc33330cfc333ccfcf3
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 11156647297
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc300e0cc3800f1000c0000c0303003c2
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c33f33c03c0f333c0cff03300ccc30f3
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 11156647337
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cc0e3c380f100c000c0f08333
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 11156647357
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f30380c20f0803100c000c03c4f0e
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 11156647377
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e00cfc0e0038c0e3c380f10008c0c00c000cf0303c2
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3ccf3f3ccf33f0cc333fcccff3
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 11156647397
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc333c38c0ef03bf0e0f080f10008c0c00c000cf03000e
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f003cc0ffc3fcf33fcff330cccf3333cfff3
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 11156647457
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380f10f08c3100c033000f0f31
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cff3033833333cfc0f
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 11156647477
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3bc0e3c3800efc083c2303bc020008c02f0f003000f0c3c03c4f02
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf303fff3003fc0ff3cff3333cc33330cfc333cccff3
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 11156647497
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e30ccc0ef038f0ef0f00f100c003c30f03c2
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf30cccf33fcccff3
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 11156647537
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f30383f10f0803c00c00f003c4f0e
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 11156647557
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cc0e3c380f100c003c0f08333
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 11156647577
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f3c383c230380f100c003c0308333
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 11156647597
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc0e3c383c200c003c03c400e
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f33ccff3303cf0f
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 11159895217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cc0e3c3800d00c00f10f08333
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 11159975217
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f303803d0f080f100c00f00fc4f0e
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 11172703217
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf30f08c3e3cf8ff3
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 11172783217
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4cfd0ff7ff000c3c30f3c00f1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf330f8f3e0cccff3
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 11188647237
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10c300cc03c43f000c033003c000c
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf330f8f3e0cccff3
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 11188647277
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83c200f80f100c00f003303f1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cff33cf833333cfc0f
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 11188647297
noncomputable def c986tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f10fc4ccc00c00f00333ccc
noncomputable def c986tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcf8c3ef0083c200fbc3e
noncomputable def c986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c986tll c986tlr
noncomputable def c986trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33f0cc3333ccccf3
noncomputable def c986trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30fc03cc0ff03f30f
noncomputable def c986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c986trl c986trr
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c986t⟩
theorem c986tll_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tll.values = true := by
  decide +kernel
theorem c986tlr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tlr.values = true := by
  decide +kernel
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c986tll c986tlr (by decide +kernel) c986tll_closed c986tlr_closed
theorem c986trl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986trl.values = true := by
  decide +kernel
theorem c986trr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986trr.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c986trl c986trr (by decide +kernel) c986trl_closed c986trr_closed
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 11188647337
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f3cf83c230f80cc00c033003c4333
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 11188647357
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f30f80c20f0833100c00cc03c4f3e
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 11188647377
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f83c230f833e0fc7ccc03c40cc00c00f03330302
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333cc33330cfc333ccfcf3
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 11188647397
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cc3e3cf80f100c00cc0f08333
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 11188647477
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cc3e3cf80f100c00fc0f08333
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 11188647497
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0f0803e30f80f100c00f003f03f1
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f33ccff3303cf0f
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 11188647537
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f30f83f10f080fc00c03f003c4f3e
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 11188647557
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f3cf83c230f80f100c00fc0fc4333
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 11188647577
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cc3e3cf80f100c00fc0f08333
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 11188647597
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0f08c3e0cf80f100c00f003f03f1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc0f33cc3f33fcff0f
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 11191895217
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f3cf83c230f80f100c03300334333
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 11191975217
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f30f80fd0f080f100c03f00fc4f3e
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 14980647237
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3bc3c20cf3b03c2fc3c403c230f0b00f1f033000f1fc0300030f00c3000c30330f0f1
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffcfccf0ffccfcfff330cfccf3f3cfccfcf330fccf0f33fcf380f3333cccff33
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 14987047237
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c23c3c7f0f10000800f1000c3c030fc03300f1
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0cf3b33ce3cf38c0ce30f0bc3c2c003bc0ce
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c1000tll c1000tlr
noncomputable def c1000trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c3ccccf33f3ccff033c00cc30333c0cc0f33
noncomputable def c1000trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fff3f33c3ff33f33fccfff330cfccf3f3
noncomputable def c1000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c1000trl c1000trr
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000trl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000trl.values = true := by
  decide +kernel
theorem c1000trr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000trr.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c1000trl c1000trr (by decide +kernel) c1000trl_closed c1000trr_closed
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 14990247237
noncomputable def c1001tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c400f1c03c430f10c033300c000c0c030f00c3f00c
noncomputable def c1001tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3b03ce30f3bc3ce30f0bc3c2fc3c403c2c0f0803ce
noncomputable def c1001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1001tll c1001tlr
noncomputable def c1001trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc3f33cfcccff33c3ccccf333cf3bf3ce03ccfcf33
noncomputable def c1001trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff303ffc0ff3c3fc00ffccfccf3f3fcfcf00ff
noncomputable def c1001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1001trl c1001trr
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1001t⟩
theorem c1001tll_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tll.values = true := by
  decide +kernel
theorem c1001tlr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tlr.values = true := by
  decide +kernel
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1001tll c1001tlr (by decide +kernel) c1001tll_closed c1001tlr_closed
theorem c1001trl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001trl.values = true := by
  decide +kernel
theorem c1001trr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001trr.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1001trl c1001trr (by decide +kernel) c1001trl_closed c1001trr_closed
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 14996647237
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36c32814c5e000daa409a366d9e08bd4d9b676009a006d9e00000000ca05317cdb650c001236e29100004db6180000000006022f500001804c5e0001430004cdb8a44
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12019626c004d86589b0000329920c09880037970262db0de5c000366db26026201b70f80000065302001236cdb44004cdb36d100016194c08098b66dc3e
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312059766441) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26db4db31b66d9b4036d86500cadb0c0018000), (unpackWindows 4 3 5 0x26298bc0048000), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312059766441) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 15003047237
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb52898098806db3e00016a50c08000006530200014a50c080005294a264c5e000daa6737800050c0000000ca066f50000180000000006022f500001804c5e000143273780036a9
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x262db52939319b6d4a4e8ce76a52938098da94a4e4c676a5293a739da94a4e8ce74a52938098d294a4e4c674a52938004da94a469ce601b6cf8004d294a46001236da91a739d294a4e
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420617173822) c1003tll c1003tlr
noncomputable def c1003trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c674a5274e339d2949d39ce6000dedc004d29489b00136a5226c098d2949d30262000de5c0000ca648300014a1920e3398db6a4e9ce6db529393198db6a4e9ce636da938004806589b
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2339806d9db9ce601b676e3398db69d39ce6db5274d3198db69d39ce636da74c098b6d49d34c66db5274e339da949d302636a5274d319da949d39ce76a5274e339b6d49d3
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695581223379) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420674218574) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1b6cdb52d4a529400da01940018000), (unpackWindows 8 3 5 0x9ce719cd31981319cde98bc0048000), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420617173822) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trl.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695581223379) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420674218574) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 15022247237
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff03cccf3fefcff833f300f08f0f1fc3c7f00c000c3c030003c433fe
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 15028647237
noncomputable def c1005tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cc03f3003ccc0f30c3ccfc03000cc000c3c0300003300cc
noncomputable def c1005tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c400f1c03c4f0f1cff30ffcc33f33cfcc0ff33ffcc
noncomputable def c1005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200652) c1005tll c1005tlr
noncomputable def c1005trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccff3fe03ccf0f330cffb33fec0f08c3c2f0f08f3fe
noncomputable def c1005trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcf3f3fcfccf0ffffccc33f30fccf3f333fccf33f3
noncomputable def c1005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c1005trl c1005trr
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1005t⟩
theorem c1005tll_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tll.values = true := by
  decide +kernel
theorem c1005tlr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tlr.values = true := by
  decide +kernel
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200652) c1005tll c1005tlr (by decide +kernel) c1005tll_closed c1005tlr_closed
theorem c1005trl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005trl.values = true := by
  decide +kernel
theorem c1005trr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005trr.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c1005trl c1005trr (by decide +kernel) c1005trl_closed c1005trr_closed
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 15038247237
noncomputable def c1006tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cc003c433ccccf30f3ccfc030c0cc000c3c030c0033c0cc
noncomputable def c1006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff833feccff8f3fec0f08c3c23c3c7f0f100f0bc3c2
noncomputable def c1006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1006tll c1006tlr
noncomputable def c1006trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcfff330cfcf33f30fccf3f33c3ccccf33f3cccff33
noncomputable def c1006trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc3fffcfffcffffc3ffccfff3c3fff0ff03fffcfff
noncomputable def c1006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c1006trl c1006trr
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1006t⟩
theorem c1006tll_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tll.values = true := by
  decide +kernel
theorem c1006tlr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tlr.values = true := by
  decide +kernel
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1006tll c1006tlr (by decide +kernel) c1006tll_closed c1006tlr_closed
theorem c1006trl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006trl.values = true := by
  decide +kernel
theorem c1006trr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006trr.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c1006trl c1006trr (by decide +kernel) c1006trl_closed c1006trr_closed
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 14977455257
noncomputable def c1007tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc0f300ccc033c0cc330ff0ffc0cf000c3c30f3c000c
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03370cd33370f10037031ff3003103c700d
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1007tll c1007tlr
noncomputable def c1007trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333cf08fc2ff08cc2f3080c23f37fcdc3083c2
noncomputable def c1007trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffccfcf3ffcffff3f0ffcf3fccccf33fcc33f
noncomputable def c1007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1007trl c1007trr
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tll.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tlr.values = true := by
  decide +kernel
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007trl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007trl.values = true := by
  decide +kernel
theorem c1007trr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007trr.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1007trl c1007trr (by decide +kernel) c1007trl_closed c1007trr_closed
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 14977495257
noncomputable def c1008tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff0f030cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c1008tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f1c0340f1c3c43f1ff330313c33f0cf333331
noncomputable def c1008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1008tll c1008tlr
noncomputable def c1008trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc20f08fcdff34cc2f3343cd03370cd33373cd
noncomputable def c1008trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcff3fcfc3fff0833333cc33f
noncomputable def c1008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1008trl c1008trr
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008tll_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tll.values = true := by
  decide +kernel
theorem c1008tlr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tlr.values = true := by
  decide +kernel
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1008tll c1008tlr (by decide +kernel) c1008tll_closed c1008tlr_closed
theorem c1008trl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008trl.values = true := by
  decide +kernel
theorem c1008trr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008trr.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1008trl c1008trr (by decide +kernel) c1008trl_closed c1008trr_closed
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 14977503257
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26b8b470f4004da38b5500018b58a040004716b2500013c5ac95357cf168d8abd40000a0535d80059b000000000601357800050c4d5f1c5a3600000003281
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4dac5a9b026a02b36fc09a8003797026b8b59e5c0048065a9b4d5e00158a80000ca6483026a02cf1b4000006530200016b14c0800058a6483
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1231522645) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x2cf168e278b4716c5ac02cf168dac500ca00140018000), (unpackWindows 4 3 5 0x26a9abc0048000), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1231522645) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 14977575257
noncomputable def c1010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3fc3ff0f033cf000c3c3033c03f0
noncomputable def c1010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f40f13f33fccc0c43f1
noncomputable def c1010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1010tll c1010tlr
noncomputable def c1010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f308ffdf3f43fdcff7ffd
noncomputable def c1010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f33ccff3f0fcf3f
noncomputable def c1010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1010trl c1010trr
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1010t⟩
theorem c1010tll_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tll.values = true := by
  decide +kernel
theorem c1010tlr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tlr.values = true := by
  decide +kernel
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1010tll c1010tlr (by decide +kernel) c1010tll_closed c1010tlr_closed
theorem c1010trl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010trl.values = true := by
  decide +kernel
theorem c1010trr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010trr.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1010trl c1010trr (by decide +kernel) c1010trl_closed c1010trr_closed
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 14977447277
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03303ccc33f3f000803c2000c3f00c003c4f033
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 14977447297
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fcf033fc0cc0f3300f0bc033000c3f00c003c73033
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 14977447337
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc03c203ccc33f33c033f00c000c0000c0c03000f1
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 14977471357
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0ff3c0cff03303ccff00df000800f1000c3f00c3c03403c2
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 14977495357
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c7ccc3c33f0cff33c0c0030c0cf3c0030f0c3f30ffc030c
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30ccccf3f0fc0c23f37fcd3337c0d3c37f0df3343c2
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 14977503357
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d03c7fcc00c400dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f0bfcd030bccdfc34ccd3f34333
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 14977575357
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33ff0f0300f000c3c30fcc3cf0
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc433103c4fcc3333ccc0f33fcc
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7cfd3ff7f3df0f433d3cf4cfd
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcff30f0833333cfc3f
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 14977583357
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3d0fc7fcc03c4c3dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f08ffdfff7cfd03f4cfd0ff4333
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 14987047377
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0ff3c0cff03303ccc03c23c03800f1000c3f00cf000bf00e
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 14990247377
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33c3fff033cc0ccf03303cccf00efc03800f1000c3f00c00f0bc033
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 14996647377
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fcf00e03ccc33f3003c403c2000c0300cfc030000e
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 15003047377
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc0f330cfccf033000cc3033fc0ccf00e00038300e000080030fc03000f100f0bf00e
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 15022247377
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03303ccc33f300f08f03e000c3f00c003c7f03e
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 15028647377
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c403f1fcf303cccff333ffcc0c333f30cffc33f00c000c00cf0ff033f0cc
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcf0ff0cfcc3ff33f3fcf33e3fcf8fc3e03f08f03e00cf80f33
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 15035047377
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc23c0f800f1fcf33ffcc00f0bff0cfc333fc0c000c3f00cfcc33fccc
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0ffccf0ff3f3fc03fe03ccc30fe3ccf8ff3e0f3f833f3
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 14977495397
noncomputable def c1026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c1026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337fcc3c33f0cf3300f1
noncomputable def c1026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1026tll c1026tlr
noncomputable def c1026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333cfc330f0803330cc333
noncomputable def c1026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fffcc03f30fcf3f
noncomputable def c1026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1026trl c1026trr
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tll_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tll.values = true := by
  decide +kernel
theorem c1026tlr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tlr.values = true := by
  decide +kernel
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1026tll c1026tlr (by decide +kernel) c1026tll_closed c1026tlr_closed
theorem c1026trl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026trl.values = true := by
  decide +kernel
theorem c1026trr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026trr.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1026trl c1026trr (by decide +kernel) c1026trl_closed c1026trr_closed
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 14977503397
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cccf033f0cf3c0030f0c3f30ffc3fcc
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcff330fcf3f0ccc0c20f08fcd3337ccdff34cf3
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 14977575397
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c43f13f33ccc0f33fccffc03f03fc0cf000c3c30f3c3c0c
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcc33333cfffd0ff4ffd0f08c3f
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 14977583397
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c43f133f7c0cf333cf000c3c30ffc3fcc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3f33ccff3fff43c20cccc3f
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 14977495437
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3ffc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfffcd0f083cd3337ccd3f34333
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c1031M : Machine 4 := unpackMachine4 14977503437
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d03c7ffc00c400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f0bfcd030bccdfc34ccd3f34333
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 14977575437
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf3f3f43c20cccff3
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 14977583437
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3333ff7ffd0f08cf3
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 14980647457
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f0800ce00f0800f1c03c703c2cc0c7f03c0c0c7003c000c0003cf00f3f031
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3ff33f3ffccc33f3fcfcf0f33f3ccff0cef0338f0ce03cccff33
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 14987047457
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc0f330cfccf033f00cf3033fc0ccf0ce00f0bc00e003c40030fc0f3f031c000bf0ce
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 14996647457
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ce6cac4026202b2ef0098ce6cbbc001259b2b11317ce6c58c000000006000004e6c1804c5e00016300004e6caa4
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c6e59ce6c400a96739b1026a59ce6c409a80b39b10000000ca040004d832814c6e00166c62f596739b1
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2402363114113) c1036tll c1036tlr
noncomputable def c1036trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1259cd959317800562e4c5f39cd8b80000065302002b39ce6c409ace739b14c6f39ce6c40003065302
noncomputable def c1036trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12c19626c098cd837970012019626c0000ca6483001339cd95809880b365e026339cd9780988003797
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82261590) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2402445375921) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x27399673016739b18328065000b360c0018000), (unpackWindows 4 3 5 0x26298bc0048000), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2402363114113) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trl.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trr.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82261590) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2402445375921) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 15012647457
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff0fe03ccc33f3003c403c2000c3f03cfc0c4f0fe
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 14977455477
noncomputable def c1038tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1c00f3c03cfc0f3f030000c03030cc0c0003c
noncomputable def c1038tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0083002cc008f0cd0033700cdf0337f0cd
noncomputable def c1038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1038tll c1038tlr
noncomputable def c1038trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccff33ffccf0f33c0f0bc3c203ccfcf33
noncomputable def c1038trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fff03f3c3ffc03ffcfcc003fc00fcf03f
noncomputable def c1038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1038trl c1038trr
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1038t⟩
theorem c1038tll_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tll.values = true := by
  decide +kernel
theorem c1038tlr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tlr.values = true := by
  decide +kernel
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1038tll c1038tlr (by decide +kernel) c1038tll_closed c1038tlr_closed
theorem c1038trl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trl.values = true := by
  decide +kernel
theorem c1038trr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trr.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1038trl c1038trr (by decide +kernel) c1038trl_closed c1038trr_closed
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 14977463477
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f002f0034f0cdfc3370031000c3f030fc0f000f1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0cfccf03ffc0fc0f3300f08f333fcccff0f3
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 14977479477
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303c2fc00803c23c33700cdf0337f0cdc03c7f03c003c73030000c03030fc0c000cd
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffc0fcf0fff00fc003fc00fcf03fccfcfff330cfcfcf3303ccf0f333fccff3f3
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 14977495477
noncomputable def c1041tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25a09ce702af682739c0026b39eb2f135680139c0001a09ce702af68000998000139eae91357800058c000000006000004e7a1804d5f39e963009a827acbc
noncomputable def c1041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4e73d35001339cf4d40004f432814d5e004f4d409a8273d354d5b39ce700004ce7abd4001b39ce700096ce739c0abdb39ce7000000003281
noncomputable def c1041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328892295616) c1041tll c1041tlr
noncomputable def c1041trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f39ce1a809bce7386a026e09ce1a935c827386aabd739ce1a935c801386aabd609ce1a80000065302026b39cf4d6af580003020001a194c0800b827386a
noncomputable def c1041trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9a82706e7026b39c1b9d357ce706af000139c1b7c004ce706df00120196a6c004e865a9b0000329920c09a8003797026b3d0de5d35780066af
noncomputable def c1041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330582599786) c1041trl c1041trr
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329240423733) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e7a9ce609cc009e86500cb3d0c0018000), (unpackWindows 4 3 5 0x26a9abc0048000), c1041t⟩
theorem c1041tll_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tll.values = true := by
  decide +kernel
theorem c1041tlr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tlr.values = true := by
  decide +kernel
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328892295616) c1041tll c1041tlr (by decide +kernel) c1041tll_closed c1041tlr_closed
theorem c1041trl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041trl.values = true := by
  decide +kernel
theorem c1041trr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041trr.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330582599786) c1041trl c1041trr (by decide +kernel) c1041trl_closed c1041trr_closed
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329240423733) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 14977503477
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26b8b470f409a8278c3d00011c5ac940006316b254d5e004f0d5357e3168d80000000ca06af6800099800000000601357800058c4d5f1c5a36000062d6281
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4dac5a9b4d5e0019abc09a8003797026b8b59e5c0048065a9b00016b14c080000ca648300133c62d56af5800030200000194c0800058a6483
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302563669) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9e3009e2d1c63168e2d8b58009e2d1b58a01940018000), (unpackWindows 4 3 5 0x26a9abc0048000), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302563669) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 14977535477
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f3c3fc33f300f080f333c0fcf0fdfc3f7f03c000c3f030003c7f002
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 14977559477
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f3c3fc33f300f080f333c0fcf0fdfc3f7f03c000c3f030003c7f002
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 14977447497
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0f330cfcc03c2000c3f03c003c7f033
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 14977447537
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff03f080f33003c40ff100f0833f3
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 14977495557
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7f3c0cf0f3cf3f3cf0ffc033000c3c30fcc3c3c
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfc3ffcfc3c20cccfcd3337ccdff34cf3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 14977503557
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d03c7ffc00c400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f0bfcd030bccdfc34ccd3f34333
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 14977575557
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f3cfc00c3c300fc03fc
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcff3f0ffcff0f083330ff4ffdfff4cf3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 14977583557
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3333ff7ffd0f08cf3
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 14987047577
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff03ccc33f33c0cfc033cc0cff0333c33803c2f003800f1000c3f03cc000bf0ce
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 14996647577
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcff0cfccf0ff3f338f0ce033380f33033c7f33c003c7f03c000c003300ccf003c2
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 15012647577
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0f330cfcc03c2000c3f03c003c4f0fe
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 15028647577
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff100f083ffcffff000f1fc3f033fc000c00ff0fc0f3f3fc
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff3fff80f333c3f8f3fe03ff833f3
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 15035047577
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff803c203f08f0fefcff3fffc000c3f03cfc3f000f1
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0ffccf0ff3cffc0f3303ff83ffe3fff833f3
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 15038247577
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f833fe003c4fffcffff003c2fcff033fc3cff0f0fc000c3f03cfc3f03ffc
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff3c3fc33ff03ffc33f303fccfffe03ff83ffe03ccc3ff3
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 14977447597
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf0ff03ccc33f3003c40030fc0f003c2
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 16267055217
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c2fc3c7f00d0000b00f1000c3c030003c4f0f1
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0cf3b33ce3cf38c0ce30f0bc3c2c003bc0ce
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c3ccccf33f3ccff033c00cc30333c0cc0f33
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fff3f33c3ff33f33fccfff330cfccf3f3
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 16270255217
noncomputable def c1059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03730f13c3c7f0f1003c700f1000c0c030f00c030f1
noncomputable def c1059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3b03ce30f3bc3ce30f0bc3c2fc03403c2c0f0803ce
noncomputable def c1059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1059tll c1059tlr
noncomputable def c1059trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc3f33cfcccff33c3ccccf333cf3bf3ce03ccfcf33
noncomputable def c1059trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff303ffc0ff3c3fc00ffccfccf3f3fcfcf00ff
noncomputable def c1059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1059trl c1059trr
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1059t⟩
theorem c1059tll_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tll.values = true := by
  decide +kernel
theorem c1059tlr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tlr.values = true := by
  decide +kernel
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1059tll c1059tlr (by decide +kernel) c1059tll_closed c1059tlr_closed
theorem c1059trl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trl.values = true := by
  decide +kernel
theorem c1059trr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trr.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1059trl c1059trr (by decide +kernel) c1059trl_closed c1059trr_closed
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 16279855217
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4beb37d94c5af9beb84004bebab454c5a000dea40048dfab45001237cdf640000003281000137e0a0409b006f9e8000000006022d50000180026d37d67a1316800050d
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12019626c004bf0589b0001829920c0988003697026337e1a5c098806fd36026337d74d80003e6fc2600000194c080003f05302000159bf0980000ca6483
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311800490721) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137e26fabeb31be759bdf37806f7e0a01940018000), (unpackWindows 4 3 5 0x26298b40048000), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311800490721) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 16283055217
noncomputable def c1061tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfb52898098806fb3600016a50c08000006530200014a50c080005294a264c5a000dea5316800050d9cda00014366d50000180000000006022d500001800000000ca0673680037a9
noncomputable def c1061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x262fb52939319bed4a4e8ce76a52938098da94a4e4c676a5293a739da94a4e8ce74a52938098d294a4e4c674a52938004da94a469ce601becd8004d294a46001237da91a739d294a4e
noncomputable def c1061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420617182006) c1061tll c1061tlr
noncomputable def c1061trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c674a5274e339d2949d39ce6000dafc004d29489b00136a5226c098d2949d30262000da5c0000ca648300014a1920e3398df6a4e9ce6fb529393198df6a4e9ce637da938004806589b
noncomputable def c1061trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2339806f9db9ce601be76e3398df69d39ce6fb5274d3198df69d39ce637da74c098bed49d34c66fb5274e339da949d302636a5274d319da949d39ce76a5274e339bed49d3
noncomputable def c1061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695581223379) c1061trl c1061trr
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420682607182) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1becfb52d4a529400de01940018000), (unpackWindows 8 3 5 0x9ce719cd31981319cda98b40048000), c1061t⟩
theorem c1061tll_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tll.values = true := by
  decide +kernel
theorem c1061tlr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tlr.values = true := by
  decide +kernel
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420617182006) c1061tll c1061tlr (by decide +kernel) c1061tll_closed c1061tlr_closed
theorem c1061trl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trl.values = true := by
  decide +kernel
theorem c1061trr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trr.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695581223379) c1061trl c1061trr (by decide +kernel) c1061trl_closed c1061trr_closed
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420682607182) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 16299055217
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fbf00dfc00803c2003c4f0f1000c3c030fc0c7f0f1
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0cfccf03ffc0fff3fefc3f833fe3cff80f33
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 16302255217
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff03cccf3fefcff833f300f0bf0f1fc03400f1000c3c0303c3c433fe
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 16257471217
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03303ccc33f3f000803c2000c000f1fc034f033
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 16257479217
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fcf033fc0cc0f3300f0bc033000c000f1fc0373033
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 16257495277
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0ff3c0cff03303ccff00df000bf00c000c0f00c003c403c2
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 16257495297
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33c3fff033cc0ccf03303ccff00d00f0bf00c000c0f00c003c7c033
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 16257495337
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc03c203ccc33f33c03000f1000c0000c0c033f00d
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 16257495437
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0fcf0ff3c033f0ffcc0f0f0000c3f03003cc3f0f0
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40f3c0fcf0ff3c3f0f0333c3ffc3fff03c0f0f33c
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cdfc334fccdfc037ff0d3c337fccd
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3f3fcf3ff03ccc33f33ff37ffcd00f083ff3
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 16257495497
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03303ccc33f3003c7f00d000c0f03cfc0f003c2
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 16257495537
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff037f30d03fc403fc003c7f00d0c3f0f33c3fcf0f03c000c00ff03f0f03cfc
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcf0ff0cfcc3ff33f3fc03c203f0bf3cdfc337fccdfff340f33
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 16257495557
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcff0cfccf0ff00f0bf30d0c3340f33fc03400f1033c4fc3c000c0f03c00cf3fc0d
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 16292711217
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff0003c7f3f00ffc0fff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c083fcd3ff37ffcd3cf37f3cd3c337f0cd0cf340fcd
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3303ccc3f3e3fcfbff3e3ccfbf33e3c0fbf03e0ccf80f3e
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffcf3fffcffcffff3ffccf0ff0cfccf3f30ffcff0ff
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 16257535277
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccf0fffc0cc03c23c0cc0f33fc3f7f03d3c3f7f00c000c3f030003c7c002
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 16257535297
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff03ccc33f33c0cfc033cc0cff033fc3f7f03d3c3f7f00c000c3f030003c403c2
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 16257535337
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccf0ff00f08f0fdfc3f40f33003c4f00cfc030000c000c3f0300c033f03d
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 16257535357
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0fffc3f403c203cccf03dfc0f7f00c000c3f030003c4f0fd
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 16257535437
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fff0fd00f080f33003c7f03d000c3f030fc0f0f0fd
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 16257535497
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0ff00f0bf03303ccff03d3c3f7f03c000c3f030003c7f0fd
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 16257535537
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff000f10fff3f3fc03ff0fffc0cff0f0fcfc3f00ff0000c3f030fc0f0f3fc
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffc3ff303ccc33f33c3fffffd00f0bf0fdfc0f4f0fdfcff40fc2
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 16257535557
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fff0fd00f080f33003c7f03d000c3f030fc0f0f0fd
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 16257535597
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff00f080f330cfcff03d3c3f7f03c000c3f030003c7f0fd
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 16257559217
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0f330cfcc03c2000c000f1fc0f7f033
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 16257575257
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fdfc0f7c0fd03fc4ffcc003c7c03d3cf30fff03c330f3f0000c0f0f003fc00fcc
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff0cfcc0fc203ccc3ff3ffff7cffd0fff7f3fdf0ff433fd03ff403c2
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 16257575337
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c3fffc3d00f080f333c33000f1000c00c0c0cc33f03d
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0xf0c0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 16257575437
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc0f330cfcff0fdfc0f4f0fd00f0bf3fc0cff0f3fc3c3f00030fc0c3f03cfc3f000f1
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 16257575457
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0f330cfcff03d000c0f0fc003c403c2
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 16257575537
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1fc0f43ffc3fff000f10cff0f3fc000c00ff03c3f00ffc
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff03f080f33fcff7fffd00f0833f3
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 16257575557
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff40ff1fc0f7f0fd03ff0fffc000c0f0fc3cff000f1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff03f080f330fff7fffd00f0833f3
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 16257575597
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff7f3fdfc3f7f03d3c3f433fd3fff00ffc0fff033fc000c0f0fc3cff000f1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff3c3fc33ff03ffc33f303fcc03c23fff7fffd03ccc3ff3
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 16257583217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff433fd3cff7f3fdfc0f4f0fd000c000f103fc7f0fd
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff03f080f333fff7fffd00f0833f3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 16257599217
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf0ff03ccc33f3fc0f40030003c403c2
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 17543847217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33f3c3fc333f03ccc33f33ccfff0c200f0800f1000c3c0313c30bf00e
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 17556647237
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc3c03f0cfc333000c30300cc00f0
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1f3c43f13fc40f10c30f0cfc30cf1
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcefc3bcce0f3bfc2fc0bcc20f0bc0e
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0ccccf33fcfc3f
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 17556647337
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bfc2f00bf02f308f0cfc30c0c00c000cf0300f1
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfccf33fcffcefc3bcce0cccc3f
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 17556647377
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xbf0c03c7c0c00c000c3030f0c
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc38c0ef03bfc2fc0bcc20f0800e
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1096tll c1096tlr
noncomputable def c1096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc33ff3803330cc333
noncomputable def c1096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fcfff330fcf3f
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trl.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trr.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 17556647457
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c033030f033c
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bc02fc08ff103c4cf1f3c7ff1
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff383ce3f38cceff0bc0efc3bcce
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f33ccff330fcf3f
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 17556647537
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc083f1f00bffc0ff0ffc03c4cfcfcf00fcf0f00300fc0c3c3cf3cfc
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcff330fcf3f0ccfcceff3bc0e0f0bfc2fc38cf3
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 17556647577
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0bfc2030bc02fc0bcc2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f33cffce0cccccefc380cef338ff3
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 17572663217
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c23c337f0cdfc00800f1000c3f030c00c7c00d
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0cfccf03ffc0fc0f33fc0f8f333fcccff0f3
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 17572671217
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0bc3c2fc337c0cd3c33403c20033400f1c03c73030000c03030fc0c300cd
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3ff33f3ffccc33f3fcfcf0f33f3ccff03ec00fbc03e03cccff33
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 17572679217
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fcf0fffc0f80f330cfcff0cdcc00800f1000c3f0303c33403c2
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 17572703217
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ac53024cda00016380998074c3500123a62d34000006530200018b58a040005316b25000000006026d580001800000000ca053368003a2d
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2678b437bc004806599b00136b1666c099e2cedb70001629920c09980036974cf74c5a109336d31675a0000329920c099e2d6697
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1322265962554) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1d314c5b16b0074b58a01940018000), (unpackWindows 4 3 5 0x26699b40048000), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1322265962554) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 17572719217
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff3ccfff33f0cfcff03e03ccc333ffc30bf0cd3c30800f1000c3f0303c33403c2
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 17572751217
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03e03ccc33f33c3f7f0fd000c3f030003c403c2
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 17572759217
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f3c3fc33f3fc0f80f333c0fff0fdfc00800f1000c3f0303c3f403c2
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 17588647237
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3333ccc0f300cc00c000cc0330cc
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3083c2cf0bc02ff300f1c3c4cc2
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333cc333f0fbcfefffb333
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fc33fffccc3ff0ff33f
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 17588647337
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc2f00bf02ff33ccc3f300f1fc3030c3c30c0c00c000cf030ccc
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f33cfffe0ccff3eff0bc3ef3f8ff3
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 17588647377
noncomputable def c1109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c4ccc00c00f00333ccc
noncomputable def c1109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf83c20c0bf02f30bfc2
noncomputable def c1109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1109tll c1109tlr
noncomputable def c1109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc33f3fbffe00cfc33
noncomputable def c1109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fcfff330fcf3f
noncomputable def c1109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1109trl c1109trr
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tll_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tll.values = true := by
  decide +kernel
theorem c1109tlr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tlr.values = true := by
  decide +kernel
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1109tll c1109tlr (by decide +kernel) c1109tll_closed c1109tlr_closed
theorem c1109trl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109trl.values = true := by
  decide +kernel
theorem c1109trr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109trr.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1109trl c1109trr (by decide +kernel) c1109trl_closed c1109trr_closed
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 17588647537
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff0ccccf3f0fbcfefff8ff3
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 17588647577
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f0bffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff330ffc3ffff8333f3f83fe3ff8cf3
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 21377447237
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0bc3c200f0800f1c03c703c23cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcf3f30cfcf33f3fcfcf3f333fccfcf33c3ccccf330fccfff33
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c1113M : Machine 4 := unpackMachine4 21377455257
noncomputable def c1113tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2229054e84a3425c8953a12830972254e84d285dc8953a134a2229000000a0c0000000000c017722000003000000153a10c00972200000a0c
noncomputable def c1113tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x222a284d5593888a8800d564e102a284d5593878a8a135564e102a20035593888a7953a128d0971e54e84a345dc7953a128d1e2a200355938
noncomputable def c1113tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 130273528372) c1113tllll c1113tlllr
noncomputable def c1113tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x97175594dc6c0002610d371b000175594dc6c88a5d565371b177170004dc6c5dc8a1355299222970004dc6c25c5c001371b000090034dc6c
noncomputable def c1113tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31404a40a000005017222800001404971754e84d700002553a135c0001754e84d7088a5d53a135c1771754e84d70
noncomputable def c1113tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412417080482924) c1113tllrl c1113tllrr
noncomputable def c1113tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412462892796516) c1113tlll c1113tllr
noncomputable def c1113tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x5dc3556624d0177035598934a5dc0d56624d7177035598934025c0000e24d00000e84d7894a5dc0000224d7177000008934025c3a10e24d
noncomputable def c1113tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c5dc3a135e5d00970e84d797405dc3a135e5d29770e84d797400003a135e5d71770d5598935c88a0000d05572228e84d4155c88a3a135e5d
noncomputable def c1113tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182365206241869) c1113tlrll c1113tlrlr
noncomputable def c1113tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c88a3553a28501e28d54e8a14a78a3553a28571e28d54e8a15c88a0d53a28501e28354e8a14a78a0d53a28571e28354e8a14a40a3553a285
noncomputable def c1113tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1e2835595625c5dc3a135589290283559562405dc3a1355892977000035625c5dc0000d58900970e84d5624a5dc3a135589
noncomputable def c1113tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6442450998665) c1113tlrrl c1113tlrrr
noncomputable def c1113tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 180363080213125) c1113tlrl c1113tlrr
noncomputable def c1113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 974177537) c1113tll c1113tlr
noncomputable def c1113trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x8431460271e28d5595625c88a355655890000000c51808078a3556558971e2835595625c88a0d56558929028d5595624a78a35565589
noncomputable def c1113trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1772255954e2a25c79565538a9771e55954e2a25c89565538a8001e55954e2a25c88000538a9772200014e2a88a41565538aa229e55954e2a
noncomputable def c1113trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 600951824141866) c1113trlll c1113trllr
noncomputable def c1113trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc51890388a5e135539c8971784d54e725dc5e135539c8000984d54e7288a5c00d539c8971700354e725dc5c00d539c8001784d54e72
noncomputable def c1113trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x25c5c00056cec00003553a12788a5c00056cec000900315b1b7176c00004c5c025b0000d3170096ce8434c5c000984315b1b
noncomputable def c1113trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182360016425751) c1113trlrl c1113trlrr
noncomputable def c1113trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 98787741298) c1113trll c1113trlr
noncomputable def c1113trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c5db0d56535772229954e5d0c05db0d5653572976c35594d5d771755955b3b0005d56556cee229755955b3b25c5d56556cedc88a00539743
noncomputable def c1113trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x3553a15f01770354e857ca5dc0d53a15f71770354e857dc88a0d53a15f2976cd5594d5dc5db3556535700000354e857c025c0d53a15f
noncomputable def c1113trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6439050826583) c1113trrll c1113trrlr
noncomputable def c1113trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa5dc6553977b72229954e5dec025c6553977b01771954e5dedc5dc3553a15f00970d54e857c05dc3553a15f29770d54e857c00006553977b
noncomputable def c1113trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71771954e5e2c05dc6553978b29771954e5e2dc5dc0053978b00970014e5e2c05dc0053978b29770014e5e2c025c6553978b
noncomputable def c1113trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 499025360164731) c1113trrrl c1113trrrr
noncomputable def c1113trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 501970902425951) c1113trrl c1113trrr
noncomputable def c1113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412415644752699) c1113trl c1113trr
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184211371087241) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x153a135564355955956135500354d54e0d538e84d8431400c500014e8430000c0000), (unpackWindows 22 3 6 0x5dc8897225dc78971e88a78001e71770a5dc01770025c5dc5c971788a5c001788a41c88a71e28a78a01e28a40a000240000), c1113t⟩
theorem c1113tllll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tllll.values = true := by
  decide +kernel
theorem c1113tlllr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlllr.values = true := by
  decide +kernel
theorem c1113tlll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 130273528372) c1113tllll c1113tlllr (by decide +kernel) c1113tllll_closed c1113tlllr_closed
theorem c1113tllrl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tllrl.values = true := by
  decide +kernel
theorem c1113tllrr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tllrr.values = true := by
  decide +kernel
theorem c1113tllr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412417080482924) c1113tllrl c1113tllrr (by decide +kernel) c1113tllrl_closed c1113tllrr_closed
theorem c1113tll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412462892796516) c1113tlll c1113tllr (by decide +kernel) c1113tlll_closed c1113tllr_closed
theorem c1113tlrll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlrll.values = true := by
  decide +kernel
theorem c1113tlrlr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlrlr.values = true := by
  decide +kernel
theorem c1113tlrl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182365206241869) c1113tlrll c1113tlrlr (by decide +kernel) c1113tlrll_closed c1113tlrlr_closed
theorem c1113tlrrl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlrrl.values = true := by
  decide +kernel
theorem c1113tlrrr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlrrr.values = true := by
  decide +kernel
theorem c1113tlrr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6442450998665) c1113tlrrl c1113tlrrr (by decide +kernel) c1113tlrrl_closed c1113tlrrr_closed
theorem c1113tlr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 180363080213125) c1113tlrl c1113tlrr (by decide +kernel) c1113tlrl_closed c1113tlrr_closed
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 974177537) c1113tll c1113tlr (by decide +kernel) c1113tll_closed c1113tlr_closed
theorem c1113trlll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trlll.values = true := by
  decide +kernel
theorem c1113trllr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trllr.values = true := by
  decide +kernel
theorem c1113trll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 600951824141866) c1113trlll c1113trllr (by decide +kernel) c1113trlll_closed c1113trllr_closed
theorem c1113trlrl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trlrl.values = true := by
  decide +kernel
theorem c1113trlrr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trlrr.values = true := by
  decide +kernel
theorem c1113trlr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182360016425751) c1113trlrl c1113trlrr (by decide +kernel) c1113trlrl_closed c1113trlrr_closed
theorem c1113trl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 98787741298) c1113trll c1113trlr (by decide +kernel) c1113trll_closed c1113trlr_closed
theorem c1113trrll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trrll.values = true := by
  decide +kernel
theorem c1113trrlr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trrlr.values = true := by
  decide +kernel
theorem c1113trrl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6439050826583) c1113trrll c1113trrlr (by decide +kernel) c1113trrll_closed c1113trrlr_closed
theorem c1113trrrl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trrrl.values = true := by
  decide +kernel
theorem c1113trrrr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trrrr.values = true := by
  decide +kernel
theorem c1113trrr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 499025360164731) c1113trrrl c1113trrrr (by decide +kernel) c1113trrrl_closed c1113trrrr_closed
theorem c1113trr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 501970902425951) c1113trrl c1113trrr (by decide +kernel) c1113trrl_closed c1113trrr_closed
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412415644752699) c1113trl c1113trr (by decide +kernel) c1113trl_closed c1113trr_closed
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184211371087241) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 21377463257
noncomputable def c1114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c400313cf33f3ccc00c7f0cc0cf3330cc000c030cc3c33333cc
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c200ccf03c2f030803c230f0800c2c0308c0cd30037c00df0334c0c2
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1114tll c1114tlr
noncomputable def c1114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f333fccfcf33c3ccccf330fcccf333fcccc333330ccfc333ccccc0f33
noncomputable def c1114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0fffcfccf03ffc0fc33f3ccfccf0f30c3cf30f3fc3ccf3f3
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1114t⟩
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tll.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlr.values = true := by
  decide +kernel
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trl.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trr.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 21377495257
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c03730d3cc0ccc00c0c300cc0fcc
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccf3cf343c20cccff3
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 21377511257
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3700dcc370cd3f300f100c00f033303f1
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff33ccff33c083c20ccc03f
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 21377535257
noncomputable def c1117tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cccc333330ccffc3300ccfc303cf0cf3c330f0000c33030033c333f0
noncomputable def c1117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc4cff1303c4ccf100fc73fcc300c733cccf33033cc0ff3000f1
noncomputable def c1117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c1117tll c1117tlr
noncomputable def c1117trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c203f0803c20c30b30c20cf0803fd30ff4c0fd30cf4cf3d333f4cffd
noncomputable def c1117trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff33cfcf0ff3f3fc033f30cfc33f3cff080f330ffcc0f3f
noncomputable def c1117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c1117trl c1117trr
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1117t⟩
theorem c1117tll_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tll.values = true := by
  decide +kernel
theorem c1117tlr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tlr.values = true := by
  decide +kernel
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c1117tll c1117tlr (by decide +kernel) c1117tll_closed c1117tlr_closed
theorem c1117trl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117trl.values = true := by
  decide +kernel
theorem c1117trr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117trr.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c1117trl c1117trr (by decide +kernel) c1117trl_closed c1117trr_closed
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 21377575257
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3330ff73fd0f08cf3
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 21377591257
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff703dccf70fd3f300f100c00f033303f1
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff33ccff30f08fc20ccfc3f
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 21380647277
noncomputable def c1120tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7f3cc003c733cc000c3000c0cf30f3cc
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cfc0ce000cfc3c200f0b03c230f08c0ce
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c1120tll c1120tlr
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fff3f33c3ff33f3ffccc33f33cfcf3f33f3ccc3f33c3cccf033fc0cc0f3333cccff33
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1120t⟩
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  decide +kernel
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 21390247277
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f08c0ce0ffc433f103fc403c20ff30cff00cf30c3f0000c0c0f003fc000f1
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ffcffff3cffc03ffc0ffc0fffc03fc3ff3c00fc0f3303f38cfce0cfccf0ff
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 21399847277
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0380f103083c230c433100c0ccc3f30f31
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff0ccccf3033b0cecf38ff3
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 21403047277
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038c023c083c23f300f100c00f033303f1
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff33ccff3c33b3ce0ccc03f
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 21412647277
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff03ccc33f33c0cc3033cc0cff03300f0800f13000833cc000c3300cccf30c0fe
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 21431847277
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e0fc4ff10f080f100c0ccc3f30cf1
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30ffb3fe0cccff3
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 21435047277
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f8cc20f08fc23f300f100c00f033303f1
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff33ccff3c3fb3fe0ccfc3f
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 21377455297
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43cd0f30fcc03c4ff00330cf000c00f00fc0ccc
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffffffc3ffcff0fff03ff0fcff30ccccf300fc0ff
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 21377463297
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f100340cd3330fcc00c0cf03fc0031
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff0fff3ff3ff3fcf03f0f0833333cfc3f
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 21377479297
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f10fc43cd3fc0ccc00c0cf00fc0fcc
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0fff3fff0fc0ff33ccff3c0ff0ff
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 21377495297
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0f10f343c23fc0ccc00c033033c0fcc
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff33f3fcf03ff0fff3f
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 21377503297
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f10f340c23330fcc00c0cf03fc0331
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff0fff3ff3fff0ff33f33ccff3c0fff3f
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 21377519297
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f10f34ccc00c0cf03fc0fcc
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f33ccff3c0ff0ff
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 21377535297
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f10ff4ccc00c0cf03fc0fcc
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f33ccff3c0ff0ff
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 21377559297
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0833303c43f10ff4ccc0f303f000c0cf03fc0fcc
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ff3fcf03ff0fccff
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 21377575297
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03f0ccccf33fcfc3f
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 21377583297
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c43f10ff4ccc00c0cf03fc0fcc
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f33ccff3c0ff0ff
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 21377591297
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f10ff4ccc00c0cf03fc0fcc
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f33ccff3c0ff0ff
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 21377599297
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0833303c43f10ff4ccc0f303f000c0cf03fc0fcc
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3ff03f0fccff3f0fccff
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 21377447337
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc0f10f08ccc00c030c3f30333
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 21377455357
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc3c20cccff30fc4fcc03c43f000c00f0333030d
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 21377463357
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3f10c34fcc00c0ccc03c43c2
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 21377471357
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc30d0308fcc00c0ccc03c43c2
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 21377479357
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c20ccc0f10c340c20f30fcc00c00cc3330331
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3f33cc3f33fccf3f
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 21377495357
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc30d0f08fcc00c0ccc03c4333
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 21377503357
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f03080f10c34fcc00c0ccc00c43c2
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 21377519357
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c2fc340c20c340f10fc4f0dff33ccc3f300cc00c00f03330331
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff30ffff300ffc3ff3cff3333cc33330cfc333cccff3
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 21377535357
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc3c20cccff30cf4fcc03c4ff000c0cf033303fd
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 21377551357
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc433d3308fcc00c00f033300f1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0ccccf33fcc33f
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 21377559357
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc33d0f08fcc00c0ccc03c4333
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 21377575357
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0cf40f10fc4ccc00c00f03f303c2
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 21377583357
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc33d0f08fcc00c0ccc03c4333
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 21377591357
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f0833d0308fcc00c0ccc03c4333
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 21377599357
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c433d0308fcc00c00cc3330331
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f03cccf33fcfc3f
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 21380647377
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc30e0cccff30fc4fcc03c43f000c00f033303c2
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 21383847377
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3f10f08fcc00c0ccc03c430e
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 21387047377
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc0c20f08fcc00c0ccc03c430e
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 21390247377
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff300fcc33f303fcc30f3033cc000c000f000f30f3cc
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3f0e030cc0f3300f080fc200fc40f020fc080f0e
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fcfff3030fc30ff03fcccff330fcc33f33cfcc3ff3
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffcf3fffc3fc33ffccffff3ff
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0x3c3300), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 21396647377
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc3c20c38fcc00c0ccc03c4333
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 21399847377
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0f080f10308fcc00c0ccc00c430e
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 21403047377
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3bf0ef03800e303830e000bfcc03c7ccc00c0ccc3f303c2
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333cc33330cfc333ccfcf3
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 21406247377
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c3bf0e0f083f10c0830eff33ccc3f300cc00c00f033300f1
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fc03f30fff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 21419047377
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20fc4cc20f08fcc00c00f033300f1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0ccccf33fcc33f
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 21422247377
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3c20cf8fcc00c0ccc03c4333
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 21428647377
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0f080f10fc4ccc00c00f03f3033e
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 21431847377
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc3c20cf8fcc00c0ccc03c4333
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 21435047377
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0cf80c20f08fcc00c0ccc03c4333
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 21438247377
noncomputable def c1167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c03f00333ccc
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cff3e00cc33e0fc43020f08f3e
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1167tll c1167tlr
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3fff3ff0fcf3f03ffff3f3ccff303cc3333ccff3333ccc3f
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tll.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tlr.values = true := by
  decide +kernel
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 21377447397
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fccf33fcc33f0f080f10fc4ccc00c00f03f30333
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 21377463437
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3370031003c7c00d3c3f3f0fc000c3f030fc0f033fc
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffc3cc33f3fc0fff333f030803c23cccc0f33
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 21377479437
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03c43f13ff0cfcf3f3ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0fff3ffc3ffc3f03ffcff3fcc33333cffcd0f34fcd0f0b03f
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 21377495437
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f08fcdff37ccd03c4ccd0f34333
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 21377503437
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03400d30340313ff3ffc03c4cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0308fcdff34ccd3c37f0df3343c2
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 21377519437
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcff3f0fcf3f0ccffcd0f0bccd0fc4ccd3f34cf3
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 21377575437
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf3f3f43c20cccff3
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 21377583437
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcff3f0ffcff0f083330ff4ffdfff4cf3
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 21377599437
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33ccff3f3f43c20ccfc3f
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c1177M : Machine 4 := unpackMachine4 21377463457
noncomputable def c1177tllll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0x2474ac00003ccc84091d1a916c97231700024767e80d49c680000093b604d2d1d0000024000c3c7444000000000000030000000028d707c0c000000007f763f130900000247c0c3c7444
noncomputable def c1177tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0x12651ec14ee2e0dcc7b839205284775592660e4814a11dd564092e49919f8b8363192022014a11dd56483925900000f3725000247414a10cf4ac1d1a177fa38d5f511260e4814a11dd564
noncomputable def c1177tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 37047001960893176980) c1177tllll c1177tlllr
noncomputable def c1177tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0x249283000000014016899833b709b6b9207468280000001401884a0c00000005004b9260cedc26dae4899947b053b8b83731f1a26414ee2e0dcc5f64803b709b8f88251ee0cedc26dae48
noncomputable def c1177tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 8 0x1d2b330000001a0f6022128000000301583924a0000000c054247468000000280d59371a0000000500400000000000c14010000005c1f030500424746a8d707c280d
noncomputable def c1177tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 12451441418981872641) c1177tllrl c1177tllrr
noncomputable def c1177tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 35619510502489460172) c1177tlll c1177tllr
noncomputable def c1177tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0x249d558000014eca100092e9fa0353827474f548000014eca18875560000053b28400002680d49cb8759259370000001a0f400247400000c683d00091d5c1f031a0f4746829fe8d70c07d
noncomputable def c1177tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 8 0x92d053b605a4d60221d40014a1591d8392750005285647400004cedfdd938fd6480880000054a3b5ee0e4800001528ed9983920000054a3b42474f40014a1490d
noncomputable def c1177tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 2646113573478142165) c1177tlrll c1177tlrlr
noncomputable def c1177tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0x17d92000014ee21fd68667800053b7f7065271e00014edfdc100134e053b7fa3765a26650edc26e71ad092d5a00053b7f604b92650edc26e71ad947b943b709b9c6b4688dba6e3e467db1
noncomputable def c1177tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 8 0x2e49838f919f928b651ee0c0014ee4a2d68998300053b928b66651edc26dae520d092e49709b6b948352651edc26dae520d7b947b709b6b94835f1a265c26dae520d
noncomputable def c1177tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 6736700881875387905) c1177tlrrl c1177tlrrr
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 7505460907423440241) c1177tlrl c1177tlrr
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 39299778140899928125) c1177tll c1177tlr
noncomputable def c1177trlll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0xb8e1123e467dfe817b949c053b70789b666527014edc1e26d4983929b8f917c9f5f1a19814edc1e26d927c683b709b668f60e49f1c26e3da2451d1a238f916c6e97526527014edc1e26d
noncomputable def c1177trllr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 8 0x925937000005281a874accc000014a06a885937000005281aa0221280000146032000000000305060080000007c0c141802091d1a000005140aa0e49280000146032
noncomputable def c1177trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 6736699037182722701) c1177trlll c1177trllr
noncomputable def c1177trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0x1f1a19814edfe11e200092d053b7f765a8685d7e6e3e45b1921d1a238f919fa06ea0221d40014edc15a092e38919f7f5444800004cedfe8d713a091d3d00053b6052a0e49d40014edc15a
noncomputable def c1177trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 8 0x9115c1f030f05e4964940000003c170009110000030f05c74ac840000003c177b949c053b7f8478a66527014edfe11e20000000305060900e2164940000003c17
noncomputable def c1177trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 21208136830435594722) c1177trlrl c1177trlrr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 8388000479260246210) c1177trll c1177trlr
noncomputable def c1177trrll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0x24edfdd8fcb78392590000052518c002474001450ac6b091d1a919fa03523c2474ac00001484530000091f03051106c24746a8e1d005c2b0000007fa35c1f13e0221640000149463
noncomputable def c1177trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 8 0x7b8392000518594ad920220001461652b498392000518594ac00247414ed8134f78088590005284737e0e49640014a11cdf00092e9f7f544938c74685dfe8e1d4503
noncomputable def c1177trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 2626913599009918159) c1177trrll c1177trrlr
noncomputable def c1177trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 9 0x1a265cc0014ee2dff7b8392053b709b75e660e4814edc26dd7947b7300053b8b7fd92022014edc26dd7092e49919f7f6354c74685e3e45b25d7f927c683b7f849966d260e4814edc26dd7
noncomputable def c1177trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 8 0x6899943b7f847b9ccb92650edfe11ee73947b943b7f847b9cdf1a26414edfdce1349947b053b7f7384dee51ec14edfdce1399947b053b7f7384c685d44edfe8e361f
noncomputable def c1177trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 13341225869276753407) c1177trrrl c1177trrrr
noncomputable def c1177trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 44247382554140828971) c1177trrl c1177trrr
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 39582621254683) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 7520304314398380597) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 8 0x3b7fa3919fa08f919f3b709b9b8f91709b8f7fa387919f7f053b7f3b7f76053b708f916c053b607fa35c00053b9fa035000528a35c1f1f03050003050000055c1f03000003000000), (unpackWindows 46 3 8 0x99949c7b949c49949c7c6899689994947b942e49949983927b8392498392648088689983947b832e49835f648083927c99947b7b947b49947b839275808875927c687c6866175f641a175f83925980885983924a80884a092e49091d3d092e389259378859371d2b3300092e00092d091d2b1d1a2300091d091d1a1d1a170000131d1a0a000009000000), c1177t⟩
theorem c1177tllll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tllll.values = true := by
  decide +kernel
theorem c1177tlllr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlllr.values = true := by
  decide +kernel
theorem c1177tlll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 37047001960893176980) c1177tllll c1177tlllr (by decide +kernel) c1177tllll_closed c1177tlllr_closed
theorem c1177tllrl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tllrl.values = true := by
  decide +kernel
theorem c1177tllrr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tllrr.values = true := by
  decide +kernel
theorem c1177tllr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 12451441418981872641) c1177tllrl c1177tllrr (by decide +kernel) c1177tllrl_closed c1177tllrr_closed
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 35619510502489460172) c1177tlll c1177tllr (by decide +kernel) c1177tlll_closed c1177tllr_closed
theorem c1177tlrll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlrll.values = true := by
  decide +kernel
theorem c1177tlrlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlrlr.values = true := by
  decide +kernel
theorem c1177tlrl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 2646113573478142165) c1177tlrll c1177tlrlr (by decide +kernel) c1177tlrll_closed c1177tlrlr_closed
theorem c1177tlrrl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlrrl.values = true := by
  decide +kernel
theorem c1177tlrrr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlrrr.values = true := by
  decide +kernel
theorem c1177tlrr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 6736700881875387905) c1177tlrrl c1177tlrrr (by decide +kernel) c1177tlrrl_closed c1177tlrrr_closed
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 7505460907423440241) c1177tlrl c1177tlrr (by decide +kernel) c1177tlrl_closed c1177tlrr_closed
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 39299778140899928125) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trlll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trlll.values = true := by
  decide +kernel
theorem c1177trllr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trllr.values = true := by
  decide +kernel
theorem c1177trll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 6736699037182722701) c1177trlll c1177trllr (by decide +kernel) c1177trlll_closed c1177trllr_closed
theorem c1177trlrl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trlrl.values = true := by
  decide +kernel
theorem c1177trlrr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trlrr.values = true := by
  decide +kernel
theorem c1177trlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 21208136830435594722) c1177trlrl c1177trlrr (by decide +kernel) c1177trlrl_closed c1177trlrr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 8388000479260246210) c1177trll c1177trlr (by decide +kernel) c1177trll_closed c1177trlr_closed
theorem c1177trrll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trrll.values = true := by
  decide +kernel
theorem c1177trrlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trrlr.values = true := by
  decide +kernel
theorem c1177trrl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 2626913599009918159) c1177trrll c1177trrlr (by decide +kernel) c1177trrll_closed c1177trrlr_closed
theorem c1177trrrl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trrrl.values = true := by
  decide +kernel
theorem c1177trrrr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trrrr.values = true := by
  decide +kernel
theorem c1177trrr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 13341225869276753407) c1177trrrl c1177trrrr (by decide +kernel) c1177trrrl_closed c1177trrrr_closed
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 44247382554140828971) c1177trrl c1177trrr (by decide +kernel) c1177trrl_closed c1177trrr_closed
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 39582621254683) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 7520304314398380597) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 21377479457
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff03ff03ffc0f3f0000c0f0f00cfc00ff0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff340fcd0ff3433cd003c40ff13c334f3cd
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1178tll c1178tlr
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffccffff3ffcf3ff30fffc3ff03ffcf0ff303ffc0ff0ffcc0fc203ccc33f3f00fc03ff
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 21377503457
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d00c40f100c0cfc3ff000d
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff0ccccf3ff340c20f08ff3
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 21377519457
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc37ccd3037c0d3c34ffc03c40fc00c00f033f03f1
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3f3fcc03f0f0833333ccc3f
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 21377583457
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c0cfc3ff03f1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf3fff43c20cccff3
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 21377599457
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff43f1f0f4cfd0ff0ffc00c03f033f00f1
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3f0f0833333cccff
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 21396647477
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0bf02f30bc020fc4c023c08ffc03f0cfc30f003003c003c3cf00f1
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3f00fcc3f3cfccf3ff38333fc38c0ef038f0ef338ff3
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 21403047477
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3bccef03800e3038f0e000bffc03c7cfc00c0cfc3ff03c2
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcff3ffcff3f33ccf33fccfc3300ccc330ccfcf3
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 21406247477
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0e0f08c0ef038ffc03c40fc00c00f033f03f1
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3f3fcc03fff3833333ccc3f
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 21419047477
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f1f0083c2f3f0ffc00c00fc33f3ffc
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30ffc3ff3fccf3f3fbffe0cccff3
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 21435047477
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbc3e33f80f100c0cfc3ff03c2
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf33ffbffe0cccff3
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 21438247477
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f83f10f0bc3e0ff0ffc00c03f033f00f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3ffff833333cccff
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 21377447537
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0fc4ffc03c4cfc00c03f00ff03c2
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 21377455557
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc3c20cccff30fc4ffc03c4cfc00c00fc0ff03cd
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 21377463557
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccf30f083333fcc3cd00340cd00c403033f0ffc03c40c2
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 21377479557
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f33ccff303fc3c20fc43cd3ff00300fc0cfc03c4333
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 21377495557
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f080f10f34cfc00c03303ff0333
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 21377503557
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f03080f10f34ffc00c0cfc0cc43c2
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 21377519557
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3cd0f08ffc00c0cfc03c4333
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 21377535557
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3fd0f08ffc00c0cfc03c4333
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 21377559557
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f33ccff333fc3c20fc43fd3ff003033f03fc03c4333
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 21377575557
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0ff40f10fc4cfc00c03f03ff03c2
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 21377583557
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3f10ff4ffc00c0cfc03c43c2
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 21377591557
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3fd0f08ffc00c0cfc03c4333
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 21377599557
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf083f10ff4ffc00c0cfc0ff00f1
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33cc3f33fcccff
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 21380647577
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0f08ffc03c4cfc00c00fc0ff03ce
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 21387047577
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc0f330cfccf033000cc3033fc0cc03ce0003800ce0000800300cff000f100f080fce
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 21390247577
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f33ccff303fc3ce0fc43c23ff00300fc0cfc03c4333
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 21396647577
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f380f10f08cfc00c03303ff0333
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 21399847577
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0f080f10308ffc00c0cfc0cc43ce
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 21403047577
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf38f0efc3bc0e0038c0e0c3830203c40023ff003033f3cfcfff03c2
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcfcf33fcfc3ffccc3333cccc33ff38033f0cccf3
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 21406247577
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3c20f38ffc00c0cfc03c4333
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 21412647577
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3c20ff8ffc00c0cfc03c4333
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 21419047577
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33f80f1f0083c2f3f0ffc00c00fc33f3ffc
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff0ccccf30ff8ffefff8ff3
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 21422247577
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fccf33fcccff0ff80f10f083fc00c0cfc3ff0333
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 21428647577
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0f080f10fc4cfc00c03f03ff03fe
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 21431847577
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3f10f08ffc00c0cfc03c43fe
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 21435047577
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3c20ff8ffc00c0cfc03c4333
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 21438247577
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fccff333fc3330f083fe3ff003033f03fc03c4cf3
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 21377447597
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fccf33fcfcff0f080f10fc4cfc00c03f03ff0333
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 22657455237
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0bc3c200f08f3cdfcf3703c20cf3400f1c03c4c0cc000c3000cf033333cd
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcf3f30cfcf33f3fcfcf3f333fccfcf33c3ccccf330fccfff33
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 22657455257
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0bc3c200f08f3cdfcf3703c20cf3700f1c0037c0cc000c0c0cc003c733cd
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcf3f30cfcf33f3fcfcf3f333fccfcf33c3ccccf330fccfff33
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 22657455297
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf340cf1333c400f1000c0c0cc33330c0f1
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3ff0f3f3c3ff003f0cf080f330cfcc0f3f
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 22657455337
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c730cc3333cc003300c00c0c303cc030c
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff0ccccf33334fcd0f08ff3
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 22657455377
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c4ccd3f370cc00c300ccc333cc
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fcff30f0833333cc03f
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 22657455537
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcff3f0ffcff0f0833333343cd3f34cf3
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 22657455577
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c4ccd3f370fc00c303cccf33fc
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcff33f0833333cfc3f
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 22657463217
noncomputable def c1224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd3c337c0cdf0034c0cd0c33700f1c00370031000c00031003c4c00d
noncomputable def c1224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c200ccf03c2f030803c230f0800c2c0308f3cd0cf3733cdfcf34c0c2
noncomputable def c1224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1224tll c1224tlr
noncomputable def c1224trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f333fccfcf33c3ccccf330fcccf333fcccc333330ccfc333ccccc0f33
noncomputable def c1224trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0fffcfccf03ffc0fc33f3ccfccf0f30c3cf30f3fc3ccf3f3
noncomputable def c1224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1224trl c1224trr
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1224t⟩
theorem c1224tll_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tll.values = true := by
  decide +kernel
theorem c1224tlr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tlr.values = true := by
  decide +kernel
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1224tll c1224tlr (by decide +kernel) c1224tll_closed c1224tlr_closed
theorem c1224trl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224trl.values = true := by
  decide +kernel
theorem c1224trr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224trr.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1224trl c1224trr (by decide +kernel) c1224trl_closed c1224trr_closed
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 22676671217
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038fcd0f0800e03c40cd00c0c303cc0ccd
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff0ccccf3cc3b0cecf38ff3
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 22708671217
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08ccd0f34fcd3fc00f100c0cf00fc03f1
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcff3f0ffcffcff833303fb0fe0ff8cf3
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 22676679217
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfcd0f083ce33c4ff100c033003c4ccd
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff33f3fcf03ff0fff3f
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 22708679217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23fc4ccd3f34cf100c03f003c43f1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03f0ccccf33fcfc3f
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 22657495237
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc3c20cccff333340f10fc43f000c00f00c30fcd
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 22657495257
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fcccd3f340f100c030c0fc43c2
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 22657495277
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fcfcd03080f100c030c33343c2
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 22657495297
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc3cd3f343c203c40cd00c03300c30ccd
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f0fccff330fff3f
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 22657495337
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfcfcd0f080f100c030c3334333
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 22657495357
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0308ccd3f3403100c030c03c43c2
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 22657495397
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33ff37ccd3f343c20337f0c03c430c00c03303c30ccd
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f00fcc3ffcffcf33fcff330cccf3333cfff3
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 22657495437
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f13334ff000c033033c033c
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcff30f0833333cfc3f
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 22657495477
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3f33ccff30cfcfc233083c233340300cf00f13f34333
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 22657495497
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fcfcd0f080f100c033c3334333
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 22657495537
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f3f343f1333433c00c00f003c43c2
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 22657495557
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfcfcd0f080f100c033c3334333
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 22657495577
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f08fcd03080f100c033c3334333
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 22657495597
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333334fcd0f080f100c03300cf00cd
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f33ccff330fcf3f
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 22657503217
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0308ccd3f340f100c00310c343c2
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 22660711217
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc30e0cccff33f343f133343f000c00f003c43c2
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 22676711217
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc3c20c38ccd00c00f13f34333
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 22692711217
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e0f0833eff343cd3f343023337ff003c7cf000c0cf03fc3ccd
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcff3ffcff3f33ccf33fccfc3300ccc330ccfcf3
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 22708711217
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0f08ccd3f340f100c00f00fc433e
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 22657519217
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc33f3fcfc3ffcfc3c20cccccd00c00f13f34cf3
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 22657535337
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc33cccff33c0c00c000c3030f0c
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccf33ff43c20cccff3
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 22657535397
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff7fcc03c40fd3c33f0c00c0c0cf033ccc
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcff00fcc3f0ccccf33fcfc3f
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 22657535537
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc33333f4ffd0f08cf3
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 22657535597
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f10fc4cfdf3f0ffc00c3c3c33f3ffc
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3f0f0833333cccff
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 22657575237
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f3ff40f133f40cc00c000c0f303c2
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 22657575257
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccf30f083333fcc3fd03f4cfd03c40300fc03cc0fc4ffd
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 22657575297
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fccf33fcc0ff0f08cfd3ff40f100c03cc0fc4333
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 22657575337
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f08cfd3ff43cc00c033003c4333
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 22657575357
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f0308cfd3ff433100c03cc03c43c2
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 22657575397
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fcffd0f080f100c03cc33f4333
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 22657575437
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3333ff7ffd0f08cf3
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 22657575457
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fcffd0f080f100c03fc33f4333
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 22657575497
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40f100c03f00ff03f1
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ccccf33fcccff
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 22657575537
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f3ff43f133f43fc00c03f003c43c2
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 22657575557
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fccfd3ff40f100c03fc0fc43c2
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 22657575577
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fcffd0f080f100c03fc33f4333
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c1265M : Machine 4 := unpackMachine4 22657575597
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233f43fd3ff40f100c03f00ff03f1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33cc3f33fcccff
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 22657583217
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3fd3ff43f100c00f133f43c2
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 22676791217
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f38ffd0f080f100c033033f4333
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 22708791217
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0f08cfd3ff40f100c03f00fc43fe
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 22657599217
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f33ccff3f3fcffd0f083f100c00f133f4333
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 23943895217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3730d03370cd3cc00f100c0c300cc300d
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccf33338fce0cccff3
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 23943975217
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f4ff000c0cf00fc00f1
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3330f08cce3f38cf3
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 23956647237
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33ccfce0cccff30f080f10fc43f000c00f00c30cce
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 23956647257
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3c233380f100c030c0fc4fce
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 23956647277
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3c233380f100c030c0308fce
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 23956647297
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cccce0f38fce03c43c200c03300c300ce
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f0fccff330fff3f
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 23956647337
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfccce3f380f100c030c0f08333
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 23956647357
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f33380c20f0803100c030c03c4fce
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 23956647377
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccef038cce00380020f08c0efc3030c3c30c0c00c000cf0300f1
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcfcf33fcfc3ffccc3333cccc33ff38033f0cccf3
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 23956647397
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38033f3380ce3338fce030bf0c03c430c00c03303c303c2
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fc03f30fff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 23956647457
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338ff10f080f100c03300cf0cf1
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcff33f3833333cfc3f
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 23956647477
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33383c23f080c200c033c03c4cc2
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0ccccf33fcc33f
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 23956647497
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fccce3f380f100c033c0f08333
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 23956647537
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f33383f10f0833c00c00f003c4fce
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 23956647557
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfccce3f380f100c033c0f08333
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 23956647577
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f3f383c233380f100c033c0308333
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 23956647597
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330338cce3f380f100c03300cf03c2
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f33ccff330fcf3f
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 23959895217
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfccce3f3830d00c00f10f08333
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 23959975217
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f333833d0f080f100c00f00fc4fce
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 23972647337
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc33cccff33c0c00c000c3030f0c
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccf333f8ffe0cccff3
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 23972647537
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3330f08cfe3ff8cf3
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 23988647237
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f33f80f10f080cc00c000c0f30ffe
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 23988647277
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccf33ff83333fcccfe0f080fe03c40300fc03cc0fc43fe
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 23988647297
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fcff3f0ffcff0ccccfe3ff80f100c03cc0f08cf3
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 23988647337
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f3ff83c233f83cc00c033003c4333
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 23988647357
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3f33f80c20f0833100c03cc03c4ffe
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 23988647377
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f8f3efcf83c20fc43020cfbfcc0f30fcc333003003c00ccf3300f1
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3ccff3f0fff330cccf3330ccffefff8033f0cccf3
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 23988647397
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fccfe3ff80f100c03cc0f08333
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 23988647477
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fccfe3ff80f100c03fc0f08333
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 23988647497
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff83c233f80f100c03f00ff03f1
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ccccf33fcccff
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 23988647537
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f33f83f10f083fc00c03f003c4ffe
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 23988647557
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3c233f80f100c03fc0fc4ffe
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 23988647577
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fccfe3ff80f100c03fc0f08333
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 23988647597
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe0f08cfe0ff80f100c03f00ff03f1
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33cc3f33fcccff
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 23991895217
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f3ff83c233f80f100c03300f34333
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 23991975217
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f33f83fd0f080f100c03f00fc4ffe
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
