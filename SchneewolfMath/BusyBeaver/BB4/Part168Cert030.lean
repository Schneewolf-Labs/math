import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1852M : Machine 4 := unpackMachine4 456997397
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c3303cc0c833320c0380c31003c40ccc000c0c0cc300c40c0d
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 457013397
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103034cc3130cc4cf3130f30cfcc000c0c0cc33330c031
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 457021397
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c800f103034c331030c4cc3133cc4003130f30cfcc03330003000330c0cc33330c031
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0300c0c33030c03b33f2cffc83c0ecc3c83f32cfcc833320f0cb3c32ccccb3cf2
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 457029397
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4c3cc33f30c031303300ccc000c000f000330cccc
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0d03034cc0d30c3403f130cc4cf31003c4c00d
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfccb3c320c0cb30320f0c83332
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f33803030cc0c3c0eccfcb3ff20c03830ce
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 457037397
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c800f103034c331030c4cc3133cc4003130f30cfcc03330003000330c0cc33330c031
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c03030cc0c3c0ecffc8300e0000f3cf2cfccb30f2cccc83c32cf0c833320fccb33f2
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 457069397
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c3303cc0c833320c0380c31003c40ccc000c0c0cc300c40c3d
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 457077397
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f30320c03800f1000c0c0cc300c40c3d
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 457093397
noncomputable def c1859tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cc33f303ff030330cccc0f3c033f0000c000f00c3c00ff0
noncomputable def c1859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf4c03d030f4cc3d003c403f1330c4c33133cc40ff1
noncomputable def c1859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1859tll c1859tlr
noncomputable def c1859trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f32cc3cb3032cf0cb333230ff40ffd303f4ccfd00ff4cffd
noncomputable def c1859trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c33ce0ff3833030f03830ceccfcb3ff20c0383cce
noncomputable def c1859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1859trl c1859trr
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1859t⟩
theorem c1859tll_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tll.values = true := by
  decide +kernel
theorem c1859tlr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tlr.values = true := by
  decide +kernel
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1859tll c1859tlr (by decide +kernel) c1859tll_closed c1859tlr_closed
theorem c1859trl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trl.values = true := by
  decide +kernel
theorem c1859trr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trr.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1859trl c1859trr (by decide +kernel) c1859trl_closed c1859trr_closed
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 457101397
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1030f4cc3130cc4cf3130f30cfcc000c0c0cc33330c031
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 457109397
noncomputable def c1861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c40fcc33f30c03103330cccc000c003f030330c3cc
noncomputable def c1861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd303f4ccfd30ff40ff130cc4cf31003c40c3d
noncomputable def c1861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1861tll c1861tlr
noncomputable def c1861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcb30f2cf3c833f20fccb3f32cf0c83332cccc800f2
noncomputable def c1861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c0c330303c0c33cecffc8300e0f0383fce
noncomputable def c1861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1861trl c1861trr
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1861t⟩
theorem c1861tll_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tll.values = true := by
  decide +kernel
theorem c1861tlr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tlr.values = true := by
  decide +kernel
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1861tll c1861tlr (by decide +kernel) c1861tll_closed c1861tlr_closed
theorem c1861trl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trl.values = true := by
  decide +kernel
theorem c1861trr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trr.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1861trl c1861trr (by decide +kernel) c1861trl_closed c1861trr_closed
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 457117397
noncomputable def c1862tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c4c3cc33f30cccc000c0c0cc0333003cc
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c80c3dcc0c8cf31330c4033130cc400f1
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1862tll c1862tlr
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c0f030fc0c03030c0383c0e0cc0f33f20f3cb3cf20c3cb33320fccb3f32cc3cb3ff2
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1862t⟩
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tll.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
