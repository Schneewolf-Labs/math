import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1905M : Machine 4 := unpackMachine4 822335287
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03300fcc30fd003cbc0fe000c7303100000f3c03c0303f3d
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 831935287
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcfc033003cbc0fe00fcf30310c3f7f00c00000f00c000c7f0fd
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 771135327
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfd03cbc0c000000c3030031
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 774335367
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303380f303c8cfd00c8c0e30c7c0c00c7c0000030000030c3d
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 790335367
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f300c80f2303803130f400c0003c00f030cfd
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 793535367
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f40f230380310000c00f03003d
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 796735367
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303c800e3038c3d33f7c0c0003c0000c4032
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 822335367
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3e03cc3323cf4cfd03c8031fc300ccf300000f003f00f030c3d
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 825535367
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f333fcc00c4f0c0000c0cf033f0c
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3e3cf83f233f4ffd03c803e
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 828735367
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f330f80f20fc8f3e33f7fcc00c7f0c0003c0cf330ffd
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 9731135387
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f33f40f20fcc0310000c00f03003d
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 22531135387
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f333fcc00c4f0c0000c0cf033f0c
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fc3f233f4ffd03c83f3
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 790335447
noncomputable def c1917tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3fc0f0f3f000003c000c03cc0
noncomputable def c1917tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3133c4031fcf3cfcfff3c31
noncomputable def c1917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1917tll c1917tlr
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfceff3bcce03c8cce0f38ffd33f7cfd3cf7ff130f7c3dfcf7ffd
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1917t⟩
theorem c1917tll_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tll.values = true := by
  decide +kernel
theorem c1917tlr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tlr.values = true := by
  decide +kernel
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1917tll c1917tlr (by decide +kernel) c1917tll_closed c1917tlr_closed
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 793535447
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3383f303cbf3d33f4cce0cf4031f0c7cc00000cc0f0f0f3d
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 796735447
noncomputable def c1919tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cc00003c00fc03fc0
noncomputable def c1919tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7ff1f0c7f31f3c4c3d
noncomputable def c1919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1919tll c1919tlr
noncomputable def c1919trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038032f3f4ffdfff40f2
noncomputable def c1919trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cfcce3c3bf0e3338fce
noncomputable def c1919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1919trl c1919trr
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1919t⟩
theorem c1919tll_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tll.values = true := by
  decide +kernel
theorem c1919tlr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tlr.values = true := by
  decide +kernel
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1919tll c1919tlr (by decide +kernel) c1919tll_closed c1919tlr_closed
theorem c1919trl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919trl.values = true := by
  decide +kernel
theorem c1919trr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919trr.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1919trl c1919trr (by decide +kernel) c1919trl_closed c1919trr_closed
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 822335447
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0f233f7cfd33fbffc00c43fc0003c3c3ff3c31
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 825535447
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4031f0c4cfc0003c00f0f3cfc
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbffd33f43fd3ff40f2
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 828735447
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3130f7c3df3f3ffc0003c00f0f0031
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8cfe3ff7ffd03cbcfe
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 2051135467
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0cb30fdc00c430fdfc3f4f03cfc0f3003c00000003cf00f00031
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33f00cffcfcc00cff033f03f3f0fcfc0f2003cb00f200fccf3f3
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 3331135467
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0cb0fdc0f40fd33f4031c0c4c3c0000c00f0f003d
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfcf2c3c8cf20fcfff3
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 8451135467
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff32fc0cbfc320c3f40031030c43cfd0fcf0333c03cf0f03c000000f003f0f0ff3c
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf03f3c3fcf3f33c03f33c33c33cf3ffcbf3f20ffc833f23c3c8fcf23cfcbfff2
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 9731135467
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03c8cfdf0c83f33cf40310cf7cc00000cc0f0f3f3d
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 14851135467
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03c83f333fccfd0003c3c00c7c32
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 16131135467
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c80f20fccc3df0f7c3c0003c0000c4cfd
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 774335487
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3033fc0ccf0ce0c33b30cefc33830fd3c0c7f0313c0f00000300f3c03c000c400f2
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 777535487
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cc03f3003c8f0cefc33bf031f00f4f03c000033000000c430fd
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 780735487
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcff033f03ccf0ce003cbc00efc33830fd0c0f7303d000c400003c000f03cfc0c70032
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 790335487
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcf0031f0c433c0003c00f0f0f3c
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cfcce33f40f2333bc33
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 793535487
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bc3303cbf3d33f4cce0cf4031f0c7cc00000cc0f0f0f3d
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 796735487
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12ea2a734000000228100120116e74004ba9ab9d0267a75158009be9d4c680000000040009b80028940267a7514a2f168000281
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1378800068b00125d3a97800008a748300014d1d20d3788005d3600000114e080003a9a3820001a75349809b80ba746
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1269402077) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x753402eb4ea174e008a00140010000), (unpackWindows 4 3 5 0x26e9bc40048000), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1269402077) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 806335487
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfef3fbc33f0c4cfd0003c3c00c40f2
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 809535487
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330fcccfe33f40f2f3fbc3130f7c3c0003c0000c7c3d
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 771135527
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff40f20cc7ffc00c4cfd0ff0cfcf3f3c3c00003c0fcf0ffc
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 790335567
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f40f2333bf3c0003c3c0cf0031
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 793535567
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f40f233380310000cc0f0f033d
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 796735567
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce03cc0f233f40320c38c3dfcf0031f300000f003f00f0f0f3d
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 822335567
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcc3f23ff40f233fbffc00c7cfc0003c3c0ff0cfd
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 825535567
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc00c7cfc0003c3c33f0ffc
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f20ff4ffd03c8cfe
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 828735567
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcccfe03c83f20ff803133f7cfc0003c3cfff0ffd
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 8451135587
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cc3f333f4c3d3cf40f2fcf3c3c0cf3f000003c00f300031
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 9731135587
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33f40f20fcc0310000cc0f0f033d
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 21251135587
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ff40f20fcfffc00c7cfc0003c3c0ff0cfd
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 22531135587
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc00c7cfc0003c3c33f0ffc
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f20ff4ffd03c83f3
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 774343247
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcc03f33cfccf0ce003cbc0f2fc33830fd3c0f7f03dc00c40000f00300031fc0c7f0fd
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 774343267
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f7f031cc0f4003100000c00cf0030f031
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc0f3f03cf30cec00c800f20c338f0ce
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 774343287
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd003c830fd3c0f7f03dcc3f700310c0c7c00c00000000c000c7f031
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f300fcf03f3f0fcff0ce000cf00cef03c800ce3c33b0033
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 774343327
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c400c0000c00f00300c
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccccef3380f230f7c3d33f40ce
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 774343347
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce0fcc0ce33f40f23338c31f0c700c000000c00c7c3d
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 774343487
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0cc03f3cc33800f20c338f0ce3c0f4f031fc0c7c03c00000c03c000c430fd
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 774343527
noncomputable def c1954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3fc0c0f03c00000cc0f300fc0
noncomputable def c1954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4331fcc4031c3f03fccff3c31
noncomputable def c1954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1954tll c1954tlr
noncomputable def c1954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f433d3fc7ff1f0f4f3d
noncomputable def c1954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bccefff40f233383ce
noncomputable def c1954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1954trl c1954trr
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1954t⟩
theorem c1954tll_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tll.values = true := by
  decide +kernel
theorem c1954tlr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tlr.values = true := by
  decide +kernel
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1954tll c1954tlr (by decide +kernel) c1954tll_closed c1954tlr_closed
theorem c1954trl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trl.values = true := by
  decide +kernel
theorem c1954trr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trr.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1954trl c1954trr (by decide +kernel) c1954trl_closed c1954trr_closed
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 774343547
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf1f0c4cf10fc43fccff00fc000303cc3f0031
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f380f20fc8ffd33f7cfdfff4cce
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 8463943207
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3100f40310000c00f000c31
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f3003ccce33f40f2033bcce
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 14863943207
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fdcc3f4f03dc00f7c03dfc0f7f0310c0c73031000c400000c0033000c00c4003d
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03f000ff003f3cfcf03f3f0fcff3f3fc33bc0ce3c33800cec03cbc0f2c033803f3
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 21263943207
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7fc000c43c00000cc0f300fc0
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf4ff1fcc4cf1f3c7ff1
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef33bffd33f7cfd3ff40f2
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fff383f3c0fc0ff
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 790343227
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f31f0c7f0c00c43310c303c0cf000c00000300c300f0c
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3f3380ce3338fcefff7cfd3ff7f3dffc7c3d33f40f2
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 790343267
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f33fcccce03cb0f2f338cfdf0c7c3dfc300000c30f0c00c7cfd
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 790343287
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7330c3cc33f30c30c33c30c00000030cc0c30330c
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdfc0f430fdcc3f7303d3c0c7f0310c0f4f03d
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ccf0cefc33800f3f03c830ce003cb00f2303cb30ce
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccc3f3f03cc03f3c0fcfc3f3
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 790343327
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7ff100c7c31fcc430c3c30c0c000000cf033f0c
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fccccef338fce3ff7ffdfcf4cfdf3f40f2
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 790343347
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100f7f31f0c4f31f3c7f0c00c430c00003003c30c31
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcfcce0338cce3f38ffdfff4cfdf0f7f3df3f40f2
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 790343367
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3df3c7c31fcc7ff1fc3030c3c30c0c000000cf030031
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff380f3f33bc0e3338fce003803203c8ffd33f7cfdfff4c0e
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 790343427
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff133c7cf1f0c7f3c00c7f310cf0fc0ff00cc00000300f300f3c
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f3bfcef3380f233383ce3ff4cfdf3f4f3df0f433dfcf7ffd
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 790343447
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1fcc4cf1f3c7f3c00c433c00003003cf3c31
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f3bffd03cbcfdfcf4cfd3ff4cce
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 790343487
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3f3380f23338cf3f0f4031f0c4f3c000033cfcf0cfd
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 790343527
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33100c7c313ff3cfc0ff3ffc03f0f3cfcf03c000000c00cf0cfc
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3f3380f23338fce3ff4cfdf3f7c3df3c7ff1fcf7ffd
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 790343547
noncomputable def c1969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d3cf7ff103c7cf130f4031f0c4f3c000033cfcf3f31
noncomputable def c1969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3333bcce3f3bffd03cbcfd03f4cfd3ff43f2
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1969t⟩
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  decide +kernel
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 790343567
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0f7c31fcc7cf13cf3f3c00003000cf0031
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fccccef338fcefff40f233f7cfd3ff40ce
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 793543207
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d3fc7ff1f0f7f3133c7c3100000310cc7cf1
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fcfcce0f38fcefff40f233f7cfd3ff4cce
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 796743207
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f4f3dfcf7cfd30f7cf1ffc7c310000031fcc7c3d
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce333bcceff3830e3c38c0e03c800ef03bf0e
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 2079943207
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7ff1f0f7cf1fcc4cf13fc433100c7c310f0000003030c0cf00f31
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f0cccfceff383f3f3380ce333bffdf3f4ffd03c83ce
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 806343227
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83f303f8cfd03c8cfef0c403130c4c0c0003000f033c3d
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 806343287
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc033f00ccf0fe303fbc0fefc3f830fdfc0c4f03d000c40000cc033f00ccc0c400f2
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 806343327
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f333f40f233f8031f0c4c0c000000cf033c3d
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 806343487
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fcc0f233fbcfef0c7c3d0003c3c00c4cfd
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 806343527
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331fcc40313ff3ffcf0c4cfcf3f3c3c00003c0fcf03fc
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfcfe03c8cfe3ffbcfd3ff7f3dffc7c3d33f7ffd
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 2095943207
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3f80fe33f83f333f7c31f0f4031000300030c40f2
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 14895943207
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcfc3f03c8cfef3f8c3df0f40310003c00f0c4cfd
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 822343227
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fdfc0f430fdfc0c40031c00c4f03d3cf3033ccccf30c0cc00003000cf0333f3cc
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3ccfccf3f3f0fcf03f330fcc33f3fc3fbc0f23c3fb00f2fc3f400f2303c803f3
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 822343247
noncomputable def c1982tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc733cc3cf33f3cc30f33c3cc0000003ccc0f3033cc
noncomputable def c1982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdfc0f400fdc03f7303d3c0c7f0310c0f4f03d
noncomputable def c1982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1982tll c1982tlr
noncomputable def c1982trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f8c0f2f03c830fefc3f400f20c3f730fd3c3f700f2
noncomputable def c1982trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccc3f3fc3f803f3c0fcfc3f3
noncomputable def c1982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1982trl c1982trr
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1982t⟩
theorem c1982tll_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tll.values = true := by
  decide +kernel
theorem c1982tlr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tlr.values = true := by
  decide +kernel
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1982tll c1982tlr (by decide +kernel) c1982tll_closed c1982tlr_closed
theorem c1982trl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982trl.values = true := by
  decide +kernel
theorem c1982trr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982trr.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1982trl c1982trr (by decide +kernel) c1982trl_closed c1982trr_closed
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 822343267
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f4ff1ffc4cf10cc7f31f3c40313f33fccff000000f00fc00f33c31
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff83fe33fbcfecff80fefff40f2f3f4f3dfcf4cfd3ff70fe
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 822343327
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c7f31ff303cc3f300313c33c0c0c3000c00003003033f0c
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfcfe03c8cfe3ffbcfd3ff7f3dffc7c3d33f7ffd
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 822343347
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc7c3df3c7f3133c4ff1f0c7fcc00c43cc00003c03f30331
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe33fbcfe3ff8ffdfff4cfd3cf7f3df3f40f2
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 822343367
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7ff130f7f31f0c4331f3c7fcc0f30fcc333000003000ccf330031
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffe03cfcfefcf8cfe3ff833e0cc80f23ff7f3d33f7cfdfff4f3e
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 822343427
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0003c00f0f3cfc
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3f8cfdf0c4c3df0f40f2
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 822343447
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0f233f7cfd33f8031f0c4ffc00003fcfff3c3d
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 822343467
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f333f40f233f8031f0c4ffc00003fcfff3c3d
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 822343527
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c310cc7f313ff3ffc00003c00ff0031
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcccfef3f8ffe3ff7ffdfcf4cfdf3f40f2
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 822343547
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c43f1f0f7ffc00003fc3ff0031
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3f80f20ff4ffdfff43f2
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 822343567
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3d0cc7f31f3c7ffc00c43fc00003c03ff3c31
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f3f3f83fe3ff80f20fc8ffd33f7cfdfff4cfe
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 825543207
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0f23ff7ffd33f8cfdf3f7c310000031f0f43fd
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 828743207
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfe0fc8cfe0ffbffdf3f4ffdf0f400000c7c3133f40f2
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 774351247
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f4f031fc0c430fdf0030003100003c000300330031
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcff0ce00fcc33f3fc03830ce303cbc0f23c038f0ce
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 774351287
noncomputable def c1996tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf031000c700310c0c4c00c00003c00000033c00c
noncomputable def c1996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cb00f2303cbf0fd0c3f730fd3c3f400f2
noncomputable def c1996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1996tll c1996tlr
noncomputable def c1996trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0cefc33830cefc03800cec033b30ce
noncomputable def c1996trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c1996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1996trl c1996trr
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1996t⟩
theorem c1996tll_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tll.values = true := by
  decide +kernel
theorem c1996tlr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tlr.values = true := by
  decide +kernel
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1996tll c1996tlr (by decide +kernel) c1996tll_closed c1996tlr_closed
theorem c1996trl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trl.values = true := by
  decide +kernel
theorem c1996trr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trr.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1996trl c1996trr (by decide +kernel) c1996trl_closed c1996trr_closed
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 774351347
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3383f303380f2f038ccef0c403130c400c0003000c030cfd
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 774351387
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c31f0c700c00030000030031
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc33f0cfccef0380ce3338033
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 774351447
noncomputable def c1999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031f00f00031c00c7003c00003c000000f0c03c
noncomputable def c1999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2fc3f400f2c03cb30fd3c0c7f0310c3f4f0fd
noncomputable def c1999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1999tll c1999tlr
noncomputable def c1999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cef033830cecc33b00ce3c03bf00e00338c0ce
noncomputable def c1999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c1999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1999trl c1999trr
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1999t⟩
theorem c1999tll_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tll.values = true := by
  decide +kernel
theorem c1999tlr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tlr.values = true := by
  decide +kernel
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1999tll c1999tlr (by decide +kernel) c1999tll_closed c1999tlr_closed
theorem c1999trl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trl.values = true := by
  decide +kernel
theorem c1999trr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trr.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1999trl c1999trr (by decide +kernel) c1999trl_closed c1999trr_closed
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 774351487
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc03f33c03830cecc338f0310c3f4c03c00003c000000c400f2
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 774351547
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf1f0c403130c40f10ff00fcc3f003c0003000c0f33fc
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f30f38ccef338fcef0380f20fc8cfd3fc7ff13ff40ce
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 2063951207
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cbf0fd003cb00f2cc0c430fd000000031c00c730fd
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ff0fccf3f3fcfcc03f3fc03bc0cef00cf03f3
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 8463951207
noncomputable def c2003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf031f0c000031cc0c7cc0000003c0000c0000300
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c830fd0c0cb30f1cf0c4fc31cccc4003d
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2003tll c2003tlr
noncomputable def c2003trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30cfc3cef00cc30ce3c038fc0ef033bccce
noncomputable def c2003trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033f030f0033f0c0f00fcf000f3003ccc0f
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3f00), c2003t⟩
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tll.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlr.values = true := by
  decide +kernel
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trl.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trr.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 790351227
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0fcfc0e33f40f2fc38c0c00c43000003000cc00c31
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 790351327
noncomputable def c2005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f2f038031000000c3030cfd
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2005t⟩
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  decide +kernel
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 790351367
noncomputable def c2006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc00ef038cfd0000c0c00c40f2
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2006t⟩
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  decide +kernel
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 790351447
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7c31fcc4cf10cf0f3c000030030f0031
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fcfcce0f38fcef03bf0e33f4ffd03c8cce
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 790351527
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef038ffd03cbf0e0cc40fc00c4c3c00003c03cf0cfd
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 790351547
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c40fd33f4f3c000003c30f0031
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e0fc8c0ef03bf0e
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 790351567
noncomputable def c2010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0efc380ce00c4cfd000030030f00f2
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2010t⟩
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  decide +kernel
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 2079951207
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133f4c313cc4cf1c3033c00003000cc00031
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ffce0ccc3f3033bcce03cbc0efc383ce
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 3366351207
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbc3203cbcfdc3f4cfd30cbc3dc0f4c3dc0c4000f00003100f40fd
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfffcf3f33fcfc3ef3c8c3e0fcc0cf
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 4646351207
noncomputable def c2013tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f70031000f7f000000003000cc0000031
noncomputable def c2013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c83032cc0cb30fd3c0f7f03d0c3f7f0fd
noncomputable def c2013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2013tll c2013tlr
noncomputable def c2013trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf03efc0fb003ec03cbc0f2000fbc03e
noncomputable def c2013trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33fc0cf3c33c00cff0fccf3f3fcfcf00cf
noncomputable def c2013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c2013trl c2013trr
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2013t⟩
theorem c2013tll_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tll.values = true := by
  decide +kernel
theorem c2013tlr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tlr.values = true := by
  decide +kernel
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2013tll c2013tlr (by decide +kernel) c2013tll_closed c2013tlr_closed
theorem c2013trl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013trl.values = true := by
  decide +kernel
theorem c2013trr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013trr.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c2013trl c2013trr (by decide +kernel) c2013trl_closed c2013trr_closed
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 9766351207
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3cbf032003c830fd0fcf4ff3d0f3f4333d03cc4f03dfff000000fc003f3c0000c40f3d
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf03f3c3fcf3c33cff3e00fcc33cffffc83ff23ffc8f3f23f3c833f2fcfc8f03e
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 2) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 2) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 2) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 11046351207
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc800f20c3f40f3d0fcf7f0323c0f43fc0000c4f0c000003f0000cf00333d
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3cf0cf033cc03f30cf3cf03e0ccf83ff20cfc8f3f23ffc80f3e
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 16166351207
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03cbc3e0fcfc3d33f40310003c0030f7c32
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 17446351207
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03cbc3e0fcfc3d33f40310003c0030f7c32
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 2095951207
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0fccc0ff3f80fe33fbc3303cbc3133f4031000300030c7c3e
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 822351327
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303cbc3efcf8031000030c3330cfd
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 822351367
noncomputable def c2020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e0fcc0f2f0f833e00c433100000c03330cfd
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2020t⟩
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  decide +kernel
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 822351467
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303cbc3e00c400033f0cfd
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 822351527
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3fbffef0f8ffd03cbf3e0cc4ffc00c4cfc00003c00ff0cfd
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 822351547
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f133f4ffc0000cfc0ff0031
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff8cfe03c83f2f0fbcfe
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 822351567
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ffbffefcf80f2f0fbcfe33f40310cc4cfc00003c03ff0ffd
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 825551207
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0f83f333f400000c40f2
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 828751207
noncomputable def c2026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe33fbcfe3ff80f20fc8cfd00000313ff7c3e
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2026t⟩
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  decide +kernel
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 2057559207
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf00f0c33b30cecc0ccc03d0c3f4003100003c0003c0c400f2
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 2060759207
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2cc0f430fdc00c8f03100003c000000c7f031
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f303cfc0f300fccf0cef003830cecc338f033
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 2073559207
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33dfccf7f03d00cf4333d3c0c7f03100003c000000c4f03d
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03cf0f3fc3cc03f3fc33bf033003c830ce3c33830f3
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 2076759207
noncomputable def c2030tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c7f031f0f03cfc0000c7cf00f0303cc0000003c000f0c03ccc0
noncomputable def c2030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d0f0f7fcf1fcfc7fff13fcc7ff31ff0c4f331fccc7f0f1
noncomputable def c2030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c2030tll c2030tlr
noncomputable def c2030trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338fcce0fc3830ce3c3380c0e00c380c320f3f40032003c8330e
noncomputable def c2030trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c03f33c03cfc0f3ccccff333ff38f0333f0cc00f3
noncomputable def c2030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2030trl c2030trr
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2030t⟩
theorem c2030tll_closed : every (GhostNGram.checkLocal c2030M c2030S 2) c2030tll.values = true := by
  decide +kernel
theorem c2030tlr_closed : every (GhostNGram.checkLocal c2030M c2030S 2) c2030tlr.values = true := by
  decide +kernel
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 2) c2030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c2030tll c2030tlr (by decide +kernel) c2030tll_closed c2030tlr_closed
theorem c2030trl_closed : every (GhostNGram.checkLocal c2030M c2030S 2) c2030trl.values = true := by
  decide +kernel
theorem c2030trr_closed : every (GhostNGram.checkLocal c2030M c2030S 2) c2030trr.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 2) c2030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2030trl c2030trr (by decide +kernel) c2030trl_closed c2030trr_closed
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 2) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 2079959207
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc400313c0c40331f03000cc000003c00000303ccc0
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f00fccf00f00c3c30ce0f3f400f2033c83cce
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 2089559207
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0cc3f333f80f203fbcfef0f7c3130f4031000300030c4cfd
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 2095959207
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcfe03f8cfe0fcfc3133f4031000300030c40f2
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 3331159207
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcfd03cb0f203f70fd0000031c0c4cfd
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffccc0f0fcf3f33fcfc0f
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 5942359207
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0fcf4ff3dffcf4003100000f3c0fcf033031
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff3f33c03c03f3003cbc0fef00ccf3f3
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 8451159247
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7331c3c73f13c3003100003003033031
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3c3f303c8cf23fcbc0f
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 8451159327
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0f20fcc031000000c3030cfd
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 8451159387
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f3003ccfd0000c0c00c40f2
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 8451159467
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c8cfd3ff7c320cf0f3c000030030f0031
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0ff3c8ff2ffcbf0f
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 8451159527
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fccffd03cbc0f0cc40fc00c4c3c00003c03cf0cfd
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 8451159547
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c40fd33f4f3c000003c30f0031
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fc83f3303cf0f
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 8451159587
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f3f03ff0f00c4cfd000030030f00f2
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 12310359207
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0f003c0330fccc0f03c8f3133f4031000030030c40ce
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 12342359207
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23cc4cfd3ff4c3100003c000c4331
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 14857559207
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03d300f7c03d3c0f4f03100003f000000c7f031
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03fcc0cff03300fccf0ce003c830cecc33bf0ce
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 14860759207
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300323c0f7f03d0c3f7f03100003f000000c7303d
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0ffc0f300fccf033f0038f0cefc33bf033
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 14863959207
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d0c3f4c03df00f4f03d000c4f031000033000fc003f031
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fc03f3300ffc03ffc33b30330c33b30ce3c33bf033
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 14873559207
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf7c310003c0000c4c3d
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf30fcfc3303c8ccef338cf3
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 14876759207
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x18860e08000004538200010860e0933bc2b8ac14cef5c42b0533b80b8ac14cef8ae2b04099800adbd00130862674004e21899d00000008a0400000001004cde00014227b680002810012011667533b9710ac1
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2675c42f8c099e210be302665c42f8c09980027970000229d20c00043074834cf60001aac099d715c5e026788571780999715c5e00130ae21380005710c264cf600170d8004971084e00138ae213809980b886e
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102829094) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x18ae215c6218843002e2b8a9715c42b5c40b886210008a00140010000), (unpackWindows 4 3 5 0x4cf604cc0048000), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102829094) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
