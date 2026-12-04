import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1900M : Machine 4 := unpackMachine4 1032989397
noncomputable def c1900tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x553db86e0d3cdf1e1b834553c786e0d3cdf6e1b834f36c001e05154b0007814000000006000006e091800154001e0500001e1b814
noncomputable def c1900tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf36c0000a04b95436f9f0ce550dbe7c005500002812e5403be7c339500ef9f0ce54786e740b956e1b9d0ce55b86e740055436f9f0
noncomputable def c1900tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795942697424) c1900tlll c1900tllr
noncomputable def c1900tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce73b7cf2a4002edf3ca90173b7cf2a4b9cedf3ca9017277cf2a4b9c9df3ca90000000ca04000412328101550dc389739c9df3ca9
noncomputable def c1900tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x154f00076c12e55b86e8f73956e1ba3df37c001db04b951e1ba3d2e730dcf2a739cc373ca9ce54001e8f73951e1ba3d
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24901008553) c1900tlrl c1900tlrr
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1463241671297) c1900tll c1900tlr
noncomputable def c1900trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb825439b628000382a58a0000e08002800050ece5403c39b73954370e6d553c786db07cdf6e1b6c1553db86db04aa28000382
noncomputable def c1900trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339c80ef54e2ab9b86df0b2ae6e1b7c22e7203bd538aae1e1b7c2a79a0002c7b2aa0000b1ecab8001df0b2ae1e1b7c2
noncomputable def c1900trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1917300247326) c1900trll c1900trlr
noncomputable def c1900trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6f9b0dc3db9be680f0f6ea79a03c3dbb2aa00f0f6ece72786d538b9cee1b54e2e730dbd53b39cc36f54e2e72786d53b39cee1b54e
noncomputable def c1900trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32aa4370dfbcaa803c376dbe6c370dfba79b0dc37edbe680f0ddbcaa90dc3db80004370483000a03c36ae9e680f0ddb
noncomputable def c1900trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2879443636078) c1900trrl c1900trrr
noncomputable def c1900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24900990286) c1900trl c1900trr
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4183061280449) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6e1b3c370dc0078436f01dfb8240038000), (unpackWindows 15 3 5 0xaa7bcdf67392e7202e554b79b6caa94f35be6e72a2e5402a80028000), c1900t⟩
theorem c1900tlll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlll.values = true := by
  decide +kernel
theorem c1900tllr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tllr.values = true := by
  decide +kernel
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795942697424) c1900tlll c1900tllr (by decide +kernel) c1900tlll_closed c1900tllr_closed
theorem c1900tlrl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlrl.values = true := by
  decide +kernel
theorem c1900tlrr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlrr.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24901008553) c1900tlrl c1900tlrr (by decide +kernel) c1900tlrl_closed c1900tlrr_closed
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1463241671297) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900trll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trll.values = true := by
  decide +kernel
theorem c1900trlr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trlr.values = true := by
  decide +kernel
theorem c1900trl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1917300247326) c1900trll c1900trlr (by decide +kernel) c1900trll_closed c1900trlr_closed
theorem c1900trrl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trrl.values = true := by
  decide +kernel
theorem c1900trrr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trrr.values = true := by
  decide +kernel
theorem c1900trr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2879443636078) c1900trrl c1900trrr (by decide +kernel) c1900trrl_closed c1900trrr_closed
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24900990286) c1900trl c1900trr (by decide +kernel) c1900trl_closed c1900trr_closed
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4183061280449) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 1033013397
noncomputable def c1901tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f30cccc30f30c0cccfcc00cf003333333000cc033300f0c000300c0c33030cf0c03f30
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd30c34cf0d30034c3f133fc4cc0d333c4c0f1033c4cf31330c4c331003c403f1
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1901tll c1901tlr
noncomputable def c1901trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e0c03b300eccfcb30f2cf3cb3ff2ccccb3032cf0c8c3cd03334cccd33f373f32
noncomputable def c1901trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33ccccc3f3300ccf33cecff3833330f33830cecc3383f0e0cc3b330ecfc3b3cce
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1901t⟩
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tll.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlr.values = true := by
  decide +kernel
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trl.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trr.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 1033029397
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f30c0cc000c00cf0003300ccc
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34c00d3303400f1330c4c33133cc403f1
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb3f32cc3cb3c320c0cb30320f0cb3332
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc03330cccc30cecffc8300e0f0383cce
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 1033037397
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f30c0cc000c00cf0003300ccc
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34c00d3303400f1330c4c33133cc403f1
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcb3cf2ccfcb3f32cc0cb3c32ccccb30f2
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc03330cccc30330f03830ce0f3383c33
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 1033069397
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d30cf4c031003c403f103330c3cc000c00cf030330cfcc
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc30ce0f3380333ccfcb3ff2cc0cb30f2cf3c8300e
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 1033077397
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf4cf3d003c403f1300f4c3cc33f30c0cc000c00cf003330c031
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcc3f33cc3cf3cf3cc0cc03330c03830ce0f3383333
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 1033093397
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c03d003c40ccc300c403f10ffc033f003fc00cf0000c030f00f3c0c0cc
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc33330cf3830ce0f3383fcecc0c80ffd33ff403fd303f4ccfd30ff4300e
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 1033109397
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d0333003cc000c00cf030330c031
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330f33803330cccc300ecc0c830f20f3c830ce
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 1033117397
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d0333003cc000c00cf030330c031
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30cccc0f330c3cc3ccecc0c8300e0c3380333
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 1096973397
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3030ccc300cc0fc000c00c033003c300c
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc343f1cfc700dc3c4cf1c0c733103c7cf1
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c38cf23fc8c0ecf34c32c334ccdf334f32
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc333338fce00cfc33
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 1096981397
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc43cc00c00ccc3333cc
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c343f1c3c4cf1f3c73f1
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c83cdc334ccdf3373cd
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccccef038f0efc38fce
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 1096989397
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc40f1c0c73cc00c4331c3333f003330f000c00f00fc03cc
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333730dc03430d0334ff1ffc43f133c7cf1cfc400d
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1911tll c1911tlr
noncomputable def c1911trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e00383f23fcb00e03c83323cc80320f373cd30c8cf2
noncomputable def c1911trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc3333f3bfceccccccef33bf0ecc38f0e03383ce
noncomputable def c1911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1911trl c1911trr
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911trl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911trl.values = true := by
  decide +kernel
theorem c1911trr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911trr.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1911trl c1911trr (by decide +kernel) c1911trl_closed c1911trr_closed
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 1097013397
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c73330000c003300ccc0c0cc
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333330cc3b330e0cccc300e03334cccdcc0cb300e
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 1097029397
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f130cc4c031330c4cf3130f300ccc3333000cc000c00cf030330cfcc
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb303230f340ccd33334cfcd33c34cc0d30c34cff100fc4c3f130034c0cd
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03b3c0e0c03b33f2cffcb300ecc3c83f32cfcc83332cf0c80332ccccb3cf2
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3fce00ccf3333cf33b30ce0f33b3f0eccc383f0e0c33b33ce
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 1097037397
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33340cf1333c400f1000c0c0cc300c4c0f1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc330ecc0c8300ecc03b330e
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 1097061397
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf4f0f1fc3c4333d300c7c031000c0c0ccf033000f1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccff00e0ccccf333ff3f73032033f43cfd3f3f4300e
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 1097069397
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f733d03f73f133c7cf1c0f40f1c0c73310f3003003330cccf330f1
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333cccfcefc38cce0ccfc0e3fc8c0e3ccbcfdcff4c3233c8f0e
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 1097093397
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff103fc03ff0000c003f00cfc0c0cc
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33330c03833ce0ff38cffd333f4c3fd03ff73032
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 1097101397
noncomputable def c1918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f10f333cc00c00ccc333031
noncomputable def c1918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdccf40fdc3f7ff10fc73f13fc703d
noncomputable def c1918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1918tll c1918tlr
noncomputable def c1918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf23fc8c0efff4c320ff73fd3ff4f32
noncomputable def c1918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccfcefc38ccef33bfce
noncomputable def c1918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1918trl c1918trr
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1918t⟩
theorem c1918tll_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tll.values = true := by
  decide +kernel
theorem c1918tlr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tlr.values = true := by
  decide +kernel
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1918tll c1918tlr (by decide +kernel) c1918tll_closed c1918tlr_closed
theorem c1918trl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918trl.values = true := by
  decide +kernel
theorem c1918trr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918trr.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1918trl c1918trr (by decide +kernel) c1918trl_closed c1918trr_closed
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 1097109397
noncomputable def c1919tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c4c3cc03f30c0cc000c00ff000f30cfcc
noncomputable def c1919tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c830f2333f4c3fd33ff4cf3d303f4c03d03fc4cff130cf40cfd
noncomputable def c1919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1919tll c1919tlr
noncomputable def c1919trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc383f0e0c03b300e0cc3b33f20ffc803f20f3cb3cf20cfcb3ff2
noncomputable def c1919trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccc3333ccccc0f33ccf383fcecc33b3cce0cf3b3fce
noncomputable def c1919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1919trl c1919trr
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1919t⟩
theorem c1919tll_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tll.values = true := by
  decide +kernel
theorem c1919tlr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tlr.values = true := by
  decide +kernel
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1919tll c1919tlr (by decide +kernel) c1919tll_closed c1919tlr_closed
theorem c1919trl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trl.values = true := by
  decide +kernel
theorem c1919trr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trr.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1919trl c1919trr (by decide +kernel) c1919trl_closed c1919trr_closed
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 1097117397
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40cfd333f4c3fd003c40ff1000c0c0cc300c4c0fd
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc3fcecc0c8300e0cf383333
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 1160973397
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f13003700f1303c403f130330c031000c30030003c000f1
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf0cce333383333cc03830cec0c3730320c0380cce
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 1160981397
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cc0c8300e0333800f1000c0c0cc300c4030d
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 1160989397
noncomputable def c1923tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x869c00000501005200000140662dc000005010004801cd564000213a365f206a684e8d97c81a992007355900005ce8d97c8000103a365f206a640e8d97c8262dc0001ce140000000000c0001480001ce1421a7000073851a9973a365f20
noncomputable def c1923tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x86a68d97d0859972073a3699400008d97d0859902073a3699486a68d97d05d0102073a3699405c81ce8da6521a987355852486a68d97d741000007355852486a60001cb3902120000768d668480001da3500002365f5d0400008d97d05d
noncomputable def c1923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1923tll c1923tlr
noncomputable def c1923trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x264081ce8d96a6a68401cd215804081ce8d96a99290000734e886a61ce8d22e01290000734e80021007348566a62c0000707800050000080e0000073a34858b705000007026a64801ce923452050000070269c1400001c0a121a00001c1e
noncomputable def c1923trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5c86801ce8dce121a0073a3736a62c01ce8dcd721a0073a68e0001401ce8c8d021a0073a3736a65ce8d921f9a9903a36487e0005ce8d921fa68481ce8d96a9972073a365a808481ce8d96a00040e8d921f9021a0073a68e
noncomputable def c1923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6357036620138) c1923trl c1923trr
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77316990093) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1ce8ce8d90073801cd0001c0000), (unpackWindows 24 3 6 0x21a99a9a100084869c98b72121a5c869021a6a65c00176a64800126a64000106a62e68480212265c8017226408010200148000140000), c1923t⟩
theorem c1923tll_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tll.values = true := by
  decide +kernel
theorem c1923tlr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tlr.values = true := by
  decide +kernel
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1923tll c1923tlr (by decide +kernel) c1923tll_closed c1923tlr_closed
theorem c1923trl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923trl.values = true := by
  decide +kernel
theorem c1923trr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923trr.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6357036620138) c1923trl c1923trr (by decide +kernel) c1923trl_closed c1923trr_closed
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77316990093) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 1161013397
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d03c34cf31330c4c331003c4c3cc33f30c0cc000c00c3033330c031
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f330c0383c0e0333b3cf2ccfcb3f32cf0cb3332cc3cb3ff2
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 1161029397
noncomputable def c1925tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c4c33130f30cfcc300c4c0cc0333003f0000c000f000330cccc
noncomputable def c1925tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33334c3cd03c34cf0d30334cc0d00c340ff1003c403f130034c30d
noncomputable def c1925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1925tll c1925tlr
noncomputable def c1925trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cb3cf20fccb3f32cc3cb3c320ccc80c320c0cb30320f0cb3332
noncomputable def c1925trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc33ce0ff3803330c3380ccecffc8300e0f0383cce
noncomputable def c1925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1925trl c1925trr
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1925t⟩
theorem c1925tll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tll.values = true := by
  decide +kernel
theorem c1925tlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlr.values = true := by
  decide +kernel
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1925tll c1925tlr (by decide +kernel) c1925tll_closed c1925tlr_closed
theorem c1925trl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trl.values = true := by
  decide +kernel
theorem c1925trr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trr.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1925trl c1925trr (by decide +kernel) c1925trl_closed c1925trr_closed
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 1161037397
noncomputable def c1926tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c4cfcc300c4cccc000c003f030330c3cc
noncomputable def c1926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334030d33cc400f103fc40f0d
noncomputable def c1926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1926tll c1926tlr
noncomputable def c1926trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcb30f2cf3cb3f32cc0cb3c32cccc800f2
noncomputable def c1926trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc0c330cccc33ce0c0383c0e033383fce
noncomputable def c1926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1926trl c1926trr
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1926t⟩
theorem c1926tll_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tll.values = true := by
  decide +kernel
theorem c1926tlr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tlr.values = true := by
  decide +kernel
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1926tll c1926tlr (by decide +kernel) c1926tll_closed c1926tlr_closed
theorem c1926trl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trl.values = true := by
  decide +kernel
theorem c1926trr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trr.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1926trl c1926trr (by decide +kernel) c1926trl_closed c1926trr_closed
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 1161061397
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf4c33d0c3c730f100cf7c031003c7c0cc000c0c0cc300c700f1
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333333cccc3ccecf3383333c3338ccce0c038f00e0333bccce
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 1161069397
noncomputable def c1928tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1b38ca07cbb0000a9d01500000a040086f2d974afa1bcb65d00000003281002003b65d00544b79954f2ed2de65500540007714000000006000004b67180f2ec001e552be800ed974
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x365b382000a0001038a8280003820021bccbbb6be86f32eed5daa0000e0bcbb365bae5002003bbbb515f6f2d5c9457c03b5726d5f00ed5c9b57dbcb5726be800f2eed
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22605576861) c1928tll c1928tlr
noncomputable def c1928trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2a76cbdb976a9db2f6e043b2de5b2810e80076baf43a001db2bd0ecb796caaf96001ecd915f665b82eb57d996e0b915f1e5b82e0000776e058000665b816b57c796e0babe5cb79b36
noncomputable def c1928trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2be580f2ddbaf97bccb76d15f65b2dc3b57c76cb70c00065b2dc3b57d96cb70c002ef32da3000076cb70d76ab65bcfa5dab96cbdb8a8ab65bcfa000a03bb68d15f1db2dc3
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724479717230) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 750154766) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6cb72de779965b23b6403c80776f2d01db2d9c0038000), (unpackWindows 11 3 5 0x16af915f79765daa5456be80010af9602a00028000), c1928t⟩
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tll.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlr.values = true := by
  decide +kernel
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22605576861) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trl.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trr.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724479717230) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 750154766) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 1161093397
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d00fc4c031003c40ff10ffc033f003fc00cf0000c030f00f3c0c0cc
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3833330f33830ce0333833cecc0c80ffd33ff403fd303f4ccfd30ff4300e
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 1161101397
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033d033c4ccf100cf400f1000c0c0cc300c4c0f1
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccccccce0cccf330e0c03b300e0cc380cce
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 1161109397
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd333f40ff100cf40f3d03f30c031000c003f03033000f1
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333303ccc0cce0cf383fce0cfc83ff233ff73032033c8300e
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 1161117397
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff403fd303f4ccfd30ff400f103fc4c0cc000c00ff0300c4033d
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30cccc0cf30cfcc33ce03f38300e00fc80ff2033383fce
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 2504965397
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0cb3c3233cc4cc3130cc400f133f30cccc30f300f0c000c0030c30330c031
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0ccf003cc33330fccc03f30f03b3ff20c03b3cf2cfccb30f2ccfc80c33
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 5064965397
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0c038030e0cccc00f1000c0c0cc300c73032
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 10184965397
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c03f303fcc0f330c0383333033cc30f2003c73032300c400303033003cc00cc43cf2
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 17864965397
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcccff0cccc330eccc3b33330c038c0f1cc0c8c031000c0c0cc003c7300e
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 10248997437
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b00fc3c4ccd30cb0fcc0c4c3c00c3c3003f00f1
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 23048997437
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf2f3c8c0e3337ccdc0c40f1c3c4c32
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 2569037437
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc32c3c4ccd303b0fcc0c4c3c00c3c3003f00f1
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 15369037437
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3c3030f30fc
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc0e3337ccd30cbc0e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 16649037437
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf3f03fccff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f303833fccfcc3233c8ccd03c70f1f337cf2
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 21769037437
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c73cf1303c7c0f1033c7c0fc300c7303c000c0f030303f000f1
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cffc33f3cc3bf30e00cfc300ecc03b30cdff3c430cdcc0c8330e
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 3849077437
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfd00c703103c4c3c03f0cf000c3c30f3c30fc
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e303bc0ffff70320ff73fd3ff4c32
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 1289117437
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cc32c3c4cfd303b0fcc0c4c3c00c3c3003f00f1
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 14089117437
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031c3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc32c3c4cfdf3f4c0e
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 15369117437
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffcc32c3c4cfd303b0fcc0c4c3c00c3c3003f00f1
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 200997457
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103f30fc00c00f0c3c3031
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cccef33800300c8c32ffc700d3034c0e
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 520997457
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0d30c8c0ec0c40f100c00fcc3f30f1
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 21769037457
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3038c0d30cbc0e33c40f1c3c70fc00c00fcc0c7cf1
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 3848973497
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e303f0320f373cd30cb03103c40fc00c0cf0c3f30f1
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 3848997497
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0e303cc32cf37032003b0f1c0c40f1c3f003033c00fc00c43cd
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 3849013497
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa88caeeba08a22ebbae80002caeeba0000aebbae80a88aaeeba08a22abbae80a88baeeba08a227caae800029f2aba02a227caae800003aee180000000006000002aee1800150001da50002aaeeba0
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5465578b9015003e54d511400f95354450000247400065577150001775dc5511400f98a90000000ca062868007cd001500000a0511400076c42a22004ae822888012ba02a1a001f3400005dc3281
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373182221216) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800040e8a220000e090da00003824450000232405402577454450095dd14a8280003820151775dd1405465577454451955dd1405402578b90151775e2e51145dd78b94450095e2e51145dd7745
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22868000a1f8a22001d198a868000a1f2a220049178a88caee45e8a232bb917a288801245e2a22ebb9178a88aaee45e8a22abb9178a889f2a45e000aebb9038002caee40e8a227ca917a288baee45e
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716104718) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173706078393) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3e412bddd7caae004a5773aee55dc7ca80038000), (unpackWindows 8 3 5 0x8a225446286950d445002a00028000), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373182221216) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716104718) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173706078393) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 3849053497
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c40fc00c0cf0f3c30fc
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c8c0e303fffd0ff73fd3ff7032
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 3849077497
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc0e303cc32cff7032c03b0f1c0c40f1c3f003033c00fc00c43fd
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 5640965497
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc32303b003c0c40f100c00fcc3f30f1
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 8969013497
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c4c0fc300c400f100cc03330000c03030cc0c33330
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330ecc03c300ecc038330e03334cccd3003400cd303373032
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 11912965497
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03c300e0c00cc00f300c400f1000c0003c303f33032
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
