import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c679M : Machine 4 := unpackMachine4 3364705217
noncomputable def c679tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c1c030430c1fcc0733013cc0400c1f0c07030130c073030000c0303000c043301
noncomputable def c679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0800c2ccc0bc3020cc08f302c0c0bc0cd00c0b00cdfc30400cd30334c302
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c679tll c679tlr
noncomputable def c679trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0cc0333cf0cfcc330f0ccfc33c30cfc03e030cc003e3030bc0c2300f8cc33
noncomputable def c679trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03ffc0f0f03ccc0ff303f3c0f0303cf333fcccc333330ccfc333ccccf0c0f
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c679t⟩
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  decide +kernel
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 4644705217
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30230c0bc302f0337f0c100334030200304f301fcc073030000c030300cc04f0c1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03ffc0ffcccc33333cccc3c0f3f0cc0c330f0cc003e3030bc0c2f00fbfc33
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 5924705217
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c1fc30430c10030700c1cc30733013cc073030000c030300cc07f301
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c2f0308f3020cc0b3302fcc0b030230c0bc0cdc0334c0cd00c0bc302
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033330ccffc33cf0ccfc3300ccccc33f30cc0c33300fbc03ec30cc3c33
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f03ffc0ff303c3c0fcf03c0c0fc303cf3330cccf3333fcccccc0f
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 11044705217
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc80400c8eccee800333b33ba1f4580769b00000000060004580001807d160000601f45da769b0
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16676d940978003a41025f66769052fa4ed3b2d0008000ecb52fa0003b2d4be83b4ecb40048076a31
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1262184985) c682tll c682tlr
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x12cec1f4c004ceccd3f001201c1f4c0000ecc4834be93b317d800076c648300123b334fc09a599d85a025f69d994809a000385a0001666b298002000058e4be800016380000076612025e01d99492fa0ecc5f6
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54223618) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2cceb3b6b4ec01da7698ed39d983b300018000), (unpackWindows 5 3 5 0x25f4025e00240020000), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1262184985) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54223618) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 12324705217
noncomputable def c683tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ad680038393b5a01d2125ad80003a25000e01d20a407680038390000000c8040020003a250000000060004480001806c120000600ed80003a25
noncomputable def c683tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1daab5a1a4076d1568693b5b455a1a5ad6d15686901da3a2a1a4ed68e8a869000f455b164003aad6c59000f6b5b165ad68e8a869
noncomputable def c683tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844286277705) c683tlll c683tllr
noncomputable def c683tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ad8007492a01da01d1509ad8000048e000001d1448ed8007492a6b5b6b5a1a4002000048e6b5aab5a1a4076dad68693b5b6b5a1a4ed8000048e
noncomputable def c683tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b60ab5b568ed85156d5a6b61455b56807c5156d5a3b603a2b569ad80e8ad5a6b5a01d150807800037526b60000dd4807c0e8ad5a
noncomputable def c683tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019652556098) c683tlrl c683tlrr
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019696998505) c683tll c683tlr
noncomputable def c683trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ad6b1f000e3a2acdc0005ad63830001455ac7c0002ad6b1f01f16b5b5680000e8a38301f0ab5b568ed85ad6d5a6b616b5b5680002ad6383
noncomputable def c683trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b5aab5acdc003aad6b3701daab5acdced6aad6b3701db455acdced6d156b373b5a3a2acddad68e8ab37000f455acddad6d156b37
noncomputable def c683trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31824849719) c683trll c683trlr
noncomputable def c683trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db4569b0c0768e926c33b5a3a49b0dad68e926c3000e01b9b0ced6806e6c301db6b5acdced6dad6b376b5b6b5acddad6806e6c3
noncomputable def c683trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf6b69b8dad6dada6c3000f4569b8c003aada6e36b5aab69b0c076dada6c36b5b4569b0c076aada6c33b5aab69b0ced6dada6c3
noncomputable def c683trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019737384643) c683trrl c683trrr
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034775351) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844733373786) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16b5956b515600e83a280018000), (unpackWindows 8 3 5 0x6b6076c1ad69dad01da001c0020000), c683t⟩
theorem c683tlll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlll.values = true := by
  decide +kernel
theorem c683tllr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tllr.values = true := by
  decide +kernel
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844286277705) c683tlll c683tllr (by decide +kernel) c683tlll_closed c683tllr_closed
theorem c683tlrl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlrl.values = true := by
  decide +kernel
theorem c683tlrr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlrr.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019652556098) c683tlrl c683tlrr (by decide +kernel) c683tlrl_closed c683tlrr_closed
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019696998505) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trll.values = true := by
  decide +kernel
theorem c683trlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trlr.values = true := by
  decide +kernel
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31824849719) c683trll c683trlr (by decide +kernel) c683trll_closed c683trlr_closed
theorem c683trrl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trrl.values = true := by
  decide +kernel
theorem c683trrr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trrr.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019737384643) c683trrl c683trrr (by decide +kernel) c683trrl_closed c683trrr_closed
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034775351) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844733373786) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 16164705217
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033403023c307f0c100334f301fcc073030000c030300cc0400c1
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0fffc3f3cccff3330f0ffc03e030cfc0c2fcc08c0c2000f83333
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 17444705217
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fc0c330cccc003e3cc08c0c2f00fbc0cd3c30400cd0cc0400300c0c33030003040302
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 18724705217
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3023cc0bf0c100337c0cd0cc0400c1000c03030cc0c0f0c1
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fff3330f0fcfc3f030cc333330308003ef00f8f333
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 22564705217
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12fa4ed3b75025f666e9052fa0ed3b75001201da8c40020003b2d4be8000ecb40978003a410012cde2865f4eda769b00000000c805f4580001800000000060004580001807d3a01da6c0000599bc25
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4b3707d300133b336fc00480707d300003b3120d2fa4ecceee0001bc1920c0048eccdbf0269666e188097da766520268000e1680000076612000800016392fa000058e025e01d99492fa0ecceee
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53969666) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ccdb378b4ec01da7698ed39d983b300018000), (unpackWindows 5 3 5 0x25f4025e00240020000), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53969666) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 2148705217
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c33e00ccf02300830200f80cd3fc00c13cc003030c033033c03cd
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 3428705217
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c030f030cc30c2000f803330cc0800cd00c080301000c030300030400c2
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 8548705217
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0cf80333c08c020c0803e0334ff00304f3000c0c3033c03cd
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 16228705217
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30308f302fcc08030200337c0cd0cc08f0c1fcc0400c10cc0400300c0c330303cc07f0c1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33f3f0fc0c3f0f0fffc3f3cccc0c330cccc003e3c30bf0c2f00fbf333
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 22628705217
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0cf80333c08c020c0803e0334ff00304f3000c0c3033c03cd
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 25188705217
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd3fc3ff00307f3033c3c3000c0c303cc3cf0
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fc33e3cf80333c0803e3f34c020c08c3e
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 3492705217
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03c33333c3cff033cc0ccf033030cc003ec000803020030400300c0c3c00100337c033
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 4772705217
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc03c0c333c0cff0330cccfc00200c0800c1000c0303000334003e
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 16292705217
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc333300c0800cdf000bf001000c0303000304003e
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 17572705217
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f030cc33333c3cff00200c0800c1000c0303000334003e
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 22692705217
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3023f37fcdf3340cd33343cdffc3cf03fc0f3000c0c3033c00c1
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cff3e0cf8f3e00cff33
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 1060705257
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20003a25000907ae894044ae0f5d80000000c80400030e320101123a32c70044ae8cb1c0000000060004480001800001461c6000448e0f5d8
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89b00707cb226cf5c1f2d36941eb85200003a30e0c0002e8c383000001d18480003d74612226cf5d24c4002000048e0009461d2393690003852
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591363787057) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7ae801d1eb800705c1e383d7460e8c83d7461c0018000), (unpackWindows 4 3 5 0x226c02240020000), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591363787057) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1060705277
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc030f00f3c033f00ccc03f30000c030300f0c000f0
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3403c1003340ccd003300ccc0f030330c0fc3000c1
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c700tll c700tlr
noncomputable def c700trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f08c0c233308c3c230c080f0230008cc0200c08cf02
noncomputable def c700trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc0c330f0cc3333003f80cfe030f8033e03cf83033
noncomputable def c700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c700trl c700trr
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700trl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trl.values = true := by
  decide +kernel
theorem c700trr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trr.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c700trl c700trr (by decide +kernel) c700trl_closed c700trr_closed
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 1060705297
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c000f00c3c03330000c030300f0c03f30
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f04330c0ffc0300c0f0303f0c
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f80c3e003f80f0200f340fcd00c08003e
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccccf330fcccf33030cccc3330cccc0f3
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1060705437
noncomputable def c702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfcf3f0f3cffc0c3cf0f3f3c
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c702tll c702tlr
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0fe0ff8f3e00f833efcfbfcd0f34fcd33340c10f040cdf334302
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tll.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tlr.values = true := by
  decide +kernel
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1060705457
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1123a457d004d8e939e001373a4e7800448f0ee9c0000000060004480001800001871c600044cf0ee9c
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x227a01e2ce40448e93c3501133a4f0d400038e3201225a01d27e0896ce749f80000000c8040020003c25
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18470213108) c703tll c703tlr
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x227b39d236c0004f0e383227a01d236d3db5273a6201133a79ab93db0003a6200003c38e0c0025278da6000001e1c480004e78712000800012388958074f45225739d3d140025273c6d0009871d2380448e9e6ae
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 592385116985) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf001e273a00749d263a4e939cf0e1e1d871c0018000), (unpackWindows 4 3 5 0x227a02240020000), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18470213108) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 592385116985) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 1124705217
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80330f3430200f8ff00304f3000c0c3033c00cd
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 37185217
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e3cc8332cccbf320334cc1f3040c100c0c30c3070cd
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1317345297
noncomputable def c706tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e01ce781f55800344c046e000e78111b80039e04696000060168600001800000000060004580001808d560000600f55800344c
noncomputable def c706tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe73c5daad0000f4c40088073c5d5a2201cf17511a8003c2d0000000c8040020003c2d046a000f0b568d0003c2d
noncomputable def c706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1549275707872) c706tll c706tlr
noncomputable def c706trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaad039e2f18f55ce787a27d5739e1e880000e78bc6446a000163968d000058e000139e0e08002000058e046a00016380000078892
noncomputable def c706trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab4000060f000e39ceb8aab78e73ae2aad001e23a80088003ae25bea01cd7380088078bd65a2201e2f596888003ae2
noncomputable def c706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883815886) c706trl c706trr
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934551559261) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 14 3 5 0x168d2235046ab7d407aad11002355bdf559eabaad0001c0020000), c706t⟩
theorem c706tll_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tll.values = true := by
  decide +kernel
theorem c706tlr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tlr.values = true := by
  decide +kernel
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1549275707872) c706tll c706tlr (by decide +kernel) c706tll_closed c706tlr_closed
theorem c706trl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trl.values = true := by
  decide +kernel
theorem c706trr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trr.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883815886) c706trl c706trr (by decide +kernel) c706trl_closed c706trr_closed
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934551559261) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 2597345297
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe31b5543080000e080f98003b2d0000000c8040020003b2d001e01c6d540fa80038d8002a01c6361f3580001800000000060004580001803cd6000d1116860000201
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4000060f01e601c57180078076ace001e000e7680f9800058e000001d9e48000463638221ce0000e08e738000382000800016380000e36abe
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1667386835842) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 13 3 5 0x1f301e6003d6861e6b9ad0739c873b087000e86100020000), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1667386835842) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 3877345297
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x38c6d54e7380003820008000ecb40f98003b2d001e01c6d540fa80038d8002a01c6361f3580001800000000060004580001803cd6000d1100000003201
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4000060f01e601c57180078076ace001e000e7680f9800058e000001d9e480004636382430e0000e096860000382000800016380000e36abe
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1680271737730) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 12 3 5 0x3e603cc007ad0c3cd735a10c3b0e739ce001c0020000), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1680271737730) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 7717345297
noncomputable def c709tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x46e000e780f55800344c3d56063d130f55b18f44c3d560031e80f55818c7a00000000060004580001808d560000600f55b18c7a0
noncomputable def c709tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x88073c5d046a000f0b407a818fc2d01eac63f0b4000000320101eec63e78000b80739e0002ec7ce7800020003c2d
noncomputable def c709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33153415648) c709tll c709tlr
noncomputable def c709trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a80735ce000001e22480003e78b9e000039e2f18002000058e000039cf1740003e73c5d000139e0e0811a800058e
noncomputable def c709trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab4318c63faad0000183eab4000c63faad006318fc0038e73ae2002201e2f58003b1f8bd60022000eb88003be73ae2
noncomputable def c709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32935720398) c709trl c709trr
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 991902813) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf9cc739b1f300e6c63c0c7b18c031800300018000), (unpackWindows 7 3 5 0x8d407a80113d56001c0020000), c709t⟩
theorem c709tll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tll.values = true := by
  decide +kernel
theorem c709tlr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlr.values = true := by
  decide +kernel
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33153415648) c709tll c709tlr (by decide +kernel) c709tll_closed c709tlr_closed
theorem c709trl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trl.values = true := by
  decide +kernel
theorem c709trr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trr.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32935720398) c709trl c709trr (by decide +kernel) c709trl_closed c709trr_closed
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 991902813) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 8997345297
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e0811a8003c2d3d560031c840020003c2d002201cf17411b80039e0002e01ce78235580001800000000060004580001803d56000d1300000003201
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e73ae2aad0000183c0088078bd6000039e2f1807a80735ce0022000eb8811a800058e000001e22480004e7838276ce0000e096ed80003820008000163aab70000db2
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3741856039810) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 12 3 5 0x5bb608d407a8011aadc7aaddb3ece739ce001c0020000), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3741856039810) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 10277345297
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe738000382d9ce0000e080088073c5d0008000f0b411a8003c2d000039cf17411b80039e0002e01ce78235580001800000000060004580001803d56000d1300000003201
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e73ae2aad0000183c0088078bd6000039e2f1807a80735ce0022000eb8800000788923d560031e88002000058e5bf60000e080004e78382046a000163aab78000db2
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2178487944066) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 12 3 5 0x5bf608d407a8011aade7aadfb3ece739ce001c0020000), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2178487944066) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 15397345297
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe31b5543480000e080f98003b2d0000000c8040020003b2d001e01c6d540fa80038d8002a01c6361f3580001800000000060004580001803cd6000d1116868000201
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4000068f01e601c57180078076ace001e000e7680f9800058e000001d9e48000463638221ce0000e08e738000382000800016380000e36abe
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1804825789314) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 13 3 5 0x1f301e6003d6869e6b9ad0739c873b487000e86900020000), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1804825789314) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 16677345297
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x38c6d54e7380003820008000ecb40f98003b2d001e01c6d540fa80038d8002a01c6361f3580001800000000060004580001803cd6000d1100000003201
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4000068f01e601c57180078076ace001e000e7680f9800058e000001d9e480004636382434e0000e096868000382000800016380000e36abe
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1817710691202) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 12 3 5 0x3e603cc007ad0d3cd735a10d3b4e739ce001c0020000), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1817710691202) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 20517345297
noncomputable def c714tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x46e000e780f55800344c3d5606bd130f55b5af44c3d560035e80f5581ad7a00000000060004580001808d560000600f55b5ad7a0
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x88073c5d046a000f0b407a81afc2d01ead6bf0b4000000320101eed6be78000b80739e0002ed7ce7800020003c2d
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33153546720) c714tll c714tlr
noncomputable def c714trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a80735ce000001e22480003e78b9e000039e2f18002000058e000039cf1740003e73c5d000139e0e0811a800058e
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab435ad6bfaad00001a3eab4000d6bfaad006b5afc0038e73ae2002201e2f58003b5f8bd60022000eb88003be73ae2
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32939914702) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996097117) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf9cc739b5f300e6d6bc0d7b5ad035a00340018000), (unpackWindows 7 3 5 0x8d407a80113d56001c0020000), c714t⟩
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tll.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33153546720) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trl.values = true := by
  decide +kernel
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32939914702) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996097117) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 23077345297
noncomputable def c715tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6e640037e80528d8bd62900eedfb17a780eecdb17a780eedeb17a785a640037e801aec003364052b4003686c3a2400006000000000060008240000600524c000060066dc003686c
noncomputable def c715tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x52b400368fc66dc00368fc66ddeb168f452b5fb168f466ddfb168f452b4db168f466dcdb168f4005419b62b8528c1bf629066ac1bf6290003d8bd62b852b5eb168f4
noncomputable def c715tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7055972590224) c715tlll c715tllr
noncomputable def c715tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x6ea4003404d0000db14c551a7400320250001eb12c3d5aa4003404d6e65fb17b00000000308016e65eb17b006e64db17b005a65eb17b005a65fb17b0000100032025
noncomputable def c715tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x1d8bd5ced00018960e020ecdeb13cad0ecdfb13cad003419b5ced6ea5eb1808d5aa5fb1808d66dc1bf486566dd8bd486552b41bf48655aa5eb1808d6ea5fb1808d
noncomputable def c715tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5683730532453) c715tlrl c715tlrr
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6211826187008) c715tll c715tlr
noncomputable def c715trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x1dfb1665a0034190767600340033a42001cdb1665a001deb1665a5aa4000262e6ea4000262e00001901a120010000120e1a74000120e0001eae1e1e0000dae2a36
noncomputable def c715trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xecc19b6ec60ecd8bd6ec66ea5ea446b65aa5fa446b66ea5fa446b652b58c032a666dd8c032a652b41a032a6001deb1669a001dfb1669a66dc1a032a65aa5ea446b6
noncomputable def c715trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7745922714) c715trll c715trlr
noncomputable def c715trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xecdfa456de5aa419b5ae652b5fb952d266ddfb952d20ecdea456de66dcdb952d252b5eb952d266dc00b52d2001d89e76ce52b400b52d252b4db952d266ddeb952d2
noncomputable def c715trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x5ad01bf72c76ed01bf72c76ed019b72c75ad18bd72c76ed18bd72c75ad0000160f6ed0000160f5aa41bf5ae65aa58bd5ae66ea58bd5ae66ea41bf5ae65ad019b72c7
noncomputable def c715trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7603192814310) c715trrl c715trrr
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1016862830278) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 413535746) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 7 0x6fd8bd7ec5eb136c419b000c000), (unpackWindows 10 2 7 0x66dc3b352b5ba95aa469d00340070010000), c715t⟩
theorem c715tlll_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlll.values = true := by
  decide +kernel
theorem c715tllr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tllr.values = true := by
  decide +kernel
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7055972590224) c715tlll c715tllr (by decide +kernel) c715tlll_closed c715tllr_closed
theorem c715tlrl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlrl.values = true := by
  decide +kernel
theorem c715tlrr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlrr.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5683730532453) c715tlrl c715tlrr (by decide +kernel) c715tlrl_closed c715tlrr_closed
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6211826187008) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trll_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trll.values = true := by
  decide +kernel
theorem c715trlr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trlr.values = true := by
  decide +kernel
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7745922714) c715trll c715trlr (by decide +kernel) c715trll_closed c715trlr_closed
theorem c715trrl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trrl.values = true := by
  decide +kernel
theorem c715trrr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trrr.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7603192814310) c715trrl c715trrr (by decide +kernel) c715trrl_closed c715trrr_closed
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1016862830278) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 413535746) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 7717345397
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f0ff3c033f0fc3c3ff303c3c0fcf0fccc3fc300ccc3f030000c030300f0c03f30
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcdfff3000c1ff333ff0cfc333f3ccff033f00c0f033fff00ffc0fff00c033f30c
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e0ffc8003e0f3c80f320c3c833f23ff340fcd0ff3433cd03334fccd3cf340332
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0f3f03cf30f0003cf3fe3fff8f00f3c3f83f3e3fcf8f33e3f0f8333e03cf8fcfe
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 20517345397
noncomputable def c717tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300ccc3f3300fcc03c30000c03030fc0c3fc30
noncomputable def c717tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f03cfc0fcf03c3c3f0f0033c3fcf0
noncomputable def c717tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c717tlll c717tllr
noncomputable def c717tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cff030330cfcc33f00c3ffc3fff00c0303c0c
noncomputable def c717tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf07ffcc00307fccc0c333f0cc0f333f3cc
noncomputable def c717tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c717tlrl c717tlrr
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c717tll c717tlr
noncomputable def c717trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33203f343fcd3ff3433cd3c3340ccd3f334f3cd
noncomputable def c717trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0f8f03e030f83ff20c3c83cf20cfc8003e
noncomputable def c717trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c717trll c717trlr
noncomputable def c717trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f8f0fe033f8ff3e3ccf80f3e0fcf800fe
noncomputable def c717trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc033f3ccfc0c3f3fff8003f3c0fcfc3f
noncomputable def c717trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c717trrl c717trrr
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c717t⟩
theorem c717tlll_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tlll.values = true := by
  decide +kernel
theorem c717tllr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tllr.values = true := by
  decide +kernel
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c717tlll c717tllr (by decide +kernel) c717tlll_closed c717tllr_closed
theorem c717tlrl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tlrl.values = true := by
  decide +kernel
theorem c717tlrr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tlrr.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c717tlrl c717tlrr (by decide +kernel) c717tlrl_closed c717tlrr_closed
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trll_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trll.values = true := by
  decide +kernel
theorem c717trlr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trlr.values = true := by
  decide +kernel
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c717trll c717trlr (by decide +kernel) c717trll_closed c717trlr_closed
theorem c717trrl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trrl.values = true := by
  decide +kernel
theorem c717trrr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trrr.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c717trrl c717trrr (by decide +kernel) c717trrl_closed c717trrr_closed
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 2597345497
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe31b554b080000e080f98003b2d0000000c8040020003b2d001e01c6d540fa80038d8002a01c6361f3580001800000000060004580001803cd6000d3116960000201
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4800060f01e601c57180078076ace001e000e7680f9800058e000001d9e48000463638221ce0000e08e738000382000800016380000e36abe
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1667386835842) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 13 3 5 0x1f301e6003d6961e6b9ad2739c873b087000e96100020000), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1667386835842) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 3877345497
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x38c6d54e7380003820008000ecb40f98003b2d001e01c6d540fa80038d8002a01c6361f3580001800000000060004580001803cd6000d3100000003201
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4800060f01e601c57180078076ace001e000e7680f9800058e000001d9e4800046363824b0e0000e096960000382000800016380000e36abe
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1680271737730) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 12 3 5 0x3e603cc007ad2c3cd735a52c3b0e739ce001c0020000), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1680271737730) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 8997345497
noncomputable def c720tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x17000739e0000f7001939e001eab631934cc01eab001934cc01eab031934cc00237000039e001ebb6318c9b801ebb0018c9b801ebb0318c9b8046ab0000018000000000001800008b0000018001ebb0000c9b801eab000034cc
noncomputable def c720tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xe73c5d0000703273c5d0023500003c2d01eab6318c7250000400003c2d0001100073c5d01eab0000c72501eab0018c72500017632739e0000f7631939e000017032739e0000000000320101eab0318c725
noncomputable def c720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060908906976) c720tll c720tlr
noncomputable def c720trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xf56318edae0000000e78bc6000f50018edae00000000788920000064e78b9e000f50318edae000040000058e000001ce78382000009ce78382000f503193c6d0000064e73c5d000f500193c6d000f563193c6d002350000058e
noncomputable def c720trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3d5690318c64f3d5696318c64f3d5690000c64f0000764e73ae23d5690000060f3d5690018c64f0000763278bd60001100003ae20001100078bd6000f5032735ce000f5632735ce0000703278bd60000700e73ae2
noncomputable def c720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052267460046) c720trl c720trr
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 31728286813) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x64e73632730327300e73631930319300193000736318c0318c0018c0000c0000300000), (unpackWindows 7 4 5 0x235000f50001101eab000070000400000), c720t⟩
theorem c720tll_closed : every (GhostNGram.checkLocal c720M c720S 3) c720tll.values = true := by
  decide +kernel
theorem c720tlr_closed : every (GhostNGram.checkLocal c720M c720S 3) c720tlr.values = true := by
  decide +kernel
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 3) c720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060908906976) c720tll c720tlr (by decide +kernel) c720tll_closed c720tlr_closed
theorem c720trl_closed : every (GhostNGram.checkLocal c720M c720S 3) c720trl.values = true := by
  decide +kernel
theorem c720trr_closed : every (GhostNGram.checkLocal c720M c720S 3) c720trr.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 3) c720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052267460046) c720trl c720trr (by decide +kernel) c720trl_closed c720trr_closed
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 3) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 31728286813) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
