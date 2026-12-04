import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1915M : Machine 4 := unpackMachine4 14121433337
noncomputable def c1915tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff303ccc0cf300f0c000c00c3000c3030cc
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff43cfd0cff400c10f00433010fc0430fd
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1915tll c1915tlr
noncomputable def c1915trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc8ccf20f3c8c0f2330c8c33233cc830f2
noncomputable def c1915trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0ffe00ffc0c3e33fc83ff2000f803fe
noncomputable def c1915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1915trl c1915trr
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1915t⟩
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tll.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlr.values = true := by
  decide +kernel
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915trl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trl.values = true := by
  decide +kernel
theorem c1915trr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trr.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1915trl c1915trr (by decide +kernel) c1915trl_closed c1915trr_closed
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 14121433437
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30040c133f4cfc00c3c30f0f3cfc
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe33cbcf200f8ffe
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 14121433497
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320304cfdf3f7cfc00c3c3033f0c01
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3ffcffef3c803e0ffbffe
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 14121433537
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffc30040c103f0cfc00c03f030f03fc
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03f83fe03fccf233f4ffdc0c803e
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 18025433217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf200fb03233f7cfd33cb0c13304c0100c30300307cc1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffc03f0fcffe0ffb3fefff8cff
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 18665433217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb03233cbcf20304cfd00c3c303007cfd
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffef0cccff
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 20521433217
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ff80ff00fb03233c80fe33f43c130f4c0100c03f00304ffd
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 21801433217
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03f8cf200f83fe3ff4c3d33f40c100c0c010f07032
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 25385433217
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc0fe33c803e0ff8ffd30f4cfd03040300fc0c010f07032
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 105505337
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf004330133330c30c303303001330303330300300c30000c030300f0c0030c
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30c33c30c30c003e030f80cc3303c8033230cc8c032003340ccd330c8ccf2
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 105585337
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c10c00400c103304c00c000c0303003cc003cc
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0cc0fe0c30c003e003f4c03200fc80f3e
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 105593337
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304c0103330cc3c04f30c03033000c0c30ccc330c
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc30cfb33e0f0f0f200fb03203f70fdcccb03e
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 9065441377
noncomputable def c1927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30040ccc33030c00c000cc03330c
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0cb0c1cc04f010304cc1
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1927tll c1927tlr
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cfc3033c3c3c30ccc3cf0f33ec0f833ec3cb3323cc80f200f80c3
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1927t⟩
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tll.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tlr.values = true := by
  decide +kernel
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 10345441377
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c3233040c1c304032300730cc33300c00c000c0c30f01
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33ccc3030f0c33f0f03e0cfb0f2ccc8f3200fb33e
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 23145441377
noncomputable def c1929tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf300f0c33c300c0c000c0000c30030cc0c
noncomputable def c1929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c8c0320c0c800c10c0043c010fc040032
noncomputable def c1929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1929tll c1929tlr
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3fc3003fc3cc30c30c0cc303f0c0c3e30fc8003e0fcc83c3203cc8cf3200fc800c3
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c1929t⟩
theorem c1929tll_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tll.values = true := by
  decide +kernel
theorem c1929tlr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tlr.values = true := by
  decide +kernel
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1929tll c1929tlr (by decide +kernel) c1929tll_closed c1929tlr_closed
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 9065441477
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c1c0cbf01cc04f010304c01f0040fc00c303cc3f0301
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcf0cfc3ff0ccc3f30c03e03cb0f230f83c3
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 10345441477
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333203cc8c032cc0c8033203cf03001000c0c03c00cf000c1
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc0cf0333c03cf000f830c30f3c833f20ffc80cc3
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 24425441477
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c1c307032c3f0c0100c303c03f3c01
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c330f8cc3f30f3c3
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 105505537
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c10c0343f0133ff0300100304c03c03cf00cf0000c030f00ffc0c3fc
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30ff0c0cfe030f800fe0c30cc3f233fc8c03200f340fcd03cc8003e
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 105585537
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c0103043c1c0f00fc00c0cf00fc03fc
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe330c3f20ff4ffdc0c803e
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 5225441577
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf000ccc3003f03233c8c0100c303c030403e
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 9065441577
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330c3c30fc80f233c803e0304c010c040fc00c303c0ff3032
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 10345441577
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80ffc0c00400c1003f00cfc000c0c03c03cf003fc
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0cc300f0c0fc303fc8003e0c3c80cf200fc830c3
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 18025441577
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8cc1f30703230040c100c3030c0f30c1
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff30fc3fc0fbc03330ccff
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 23145441577
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffc03e33c83f2330cc0103040fc00c303c0ff3032
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 169489217
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1c034f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f03e0cfb33ecccb0f203370cdc0c803e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 7849505217
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc80cdc33430d003700dcc370c13c040c13cc00300cc33303004cc1
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cfc30f33e030ccc3c0fb0f200fb33230c83323cc833e
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 20649505217
noncomputable def c1942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc13fc0c0100c03f0cfc0f01
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cd0c3730d003700d3034f0d
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1942tll c1942tlr
noncomputable def c1942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cfb0f2cfc803e0ccb33200cb03230c8f32
noncomputable def c1942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fccc33f0c0ffcff80c303fb0fe0ffb0c3
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1942t⟩
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tll.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tlr.values = true := by
  decide +kernel
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942trl.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942trr.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 7849545217
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfd333f7ccfd300f4f0c1fc3040cfdcc007f3300c0073330000c033303ccc000c1
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0c30cf33efccfb30c30ccf8003ef00f8c0323f3f7fcfdcc0cb333e
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 20649545217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff4fffdfc3f7c03d3c3f40ffd003043001fc004f3f0000c033f0fcfc0c03d
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fcf0c3fcff830c3fc30ff03e0cffb3032300cbc032000f8f3fe
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 169569377
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf4303d00cf40fc10030403c1300f40fcc0333003cc03fc000300c3c00cf0003303001
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c0ffe0c30c0cfe000f800fe00ff803320fff4c03200ff43f3d0c3f43cfd0cff40f32
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 169569397
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d30040c10f040cc00c0cf00fc03cc
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc303f83fe0c0f03233f43fd3ff403e
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 169569577
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40c10f0703d03f03fc00c0cf00fc0c01
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fe0ff8cc3c0c83f233f43fd3ff403e
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 169569597
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40c10f0703d03f03fc00c0cf00fc0c01
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe330f03233f43fd3ff403e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 7849585217
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c1c304cc13cc0c0100c0330ccc0f01
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd30f733d3cf70fd
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1949tll c1949tlr
noncomputable def c1949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833e0fcb3f2cccb0f233c8ff2
noncomputable def c1949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcf0cfc30f3ccc3c3f83fecff83c3
noncomputable def c1949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1949trl c1949trr
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949trl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949trl.values = true := by
  decide +kernel
theorem c1949trr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949trr.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1949trl c1949trr (by decide +kernel) c1949trl_closed c1949trr_closed
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 20649585217
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3fe330c03ec0c8cf203f8cfdc0f4c3d03040300fc0c010f04ffd
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 7977489217
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd03070c13304f30300433000c0c30ccc0f01
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fc33ccc33f0f00fc0f833ecccb0f200fb33e
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 7977505217
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccb0320cc80cdc304cc1c334f013cc0c010cc0030c0c0c30ccc00c1
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfcc3c0cfc03cfc3003c30fc30f33e030f03ec3c803e0cf8cc3
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 7977513217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f0c0c0c3330c0cdc0c8c0100c0c30030403e
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 7977585217
noncomputable def c1954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c1954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23ff7032cccb0fd30f4f3d03f4cfd
noncomputable def c1954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1954tll c1954tlr
noncomputable def c1954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff80fec3f83fec0f833ecfc8ff200fb33e
noncomputable def c1954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00f0f0f3c33f0f30f
noncomputable def c1954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1954trl c1954trr
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1954t⟩
theorem c1954tll_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tll.values = true := by
  decide +kernel
theorem c1954tlr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tlr.values = true := by
  decide +kernel
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1954tll c1954tlr (by decide +kernel) c1954tll_closed c1954tlr_closed
theorem c1954trl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trl.values = true := by
  decide +kernel
theorem c1954trr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trr.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1954trl c1954trr (by decide +kernel) c1954trl_closed c1954trr_closed
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 7977593217
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fdc0c8cc103070c103f4f30300433000c0c30ccc0f01
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f00fcf0cfc3cc3f33e330f03ec3c803e0cf83c3
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 10537441217
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32c3c8332c0c8c32cccb0c13304f0100c0c010304032
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c30f003f00fcc3f0c3330f33ec0f833e030cfc3
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 14377489217
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33043cc10030430c1cc30733300c0040330000c330300ccc33001
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c3300fc033e30cf830c3300c8003e303340ccd33334c03e
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 14377513217
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3340c100c0c3030070c1
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc300fc0c30c0f3033c0f0c3
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 14377577217
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030070c1
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe330c03e03f70fdc0c80fe
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 20777505217
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320cc83cdcf34fcd3034f0d0f073c13f04ccd
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffb33e03fb0fe00fb03e3ccb0f2cfc833e
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33f03ff0ff00ff03fc30ccc33f0c33f
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 20777513217
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cb3f23f37032ccc8ccd0f34c0dcf04fc13c373cd
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c30c0f3033c0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f0f0f3c33f0c33f
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 20777585217
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0f03f03fc3fe0fc803e03f8cc3
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 20777593217
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0f03f03fc3fec0c803e03f8cc3
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 23337441217
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff330c3c3c0fccf20fc80c100c0c01c0c803e
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 425505237
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe330cc0dc0c803e30040c100c00f00c303c1
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 425553237
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc30c010304c0c00c303003c030c
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0f80fef00f0320f073c130f403e
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 425585237
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe330cc3dc0c803e30040c100c00f00c303c1
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 425441257
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc3c0c803e30040300c300c1
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 425585277
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3303f830c3000f8c032003c80f3e0cf0400c103304030c000c00f300c007303d
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 425441297
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c100c30c30c000c0033030cc03001
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c00c3c030c30c3300f8033ecf304c032000f8c33e
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 425441337
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c833010fc0400c103c303001000c00c3000c303c01
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0c0c3e0c30c3cc330fc8cff233cc8c0f2333c8003e
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 425441357
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c10330400c10f0073c010c3043001cc004030c000c0033030c300c01
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c330cf830c30330c003e300f80332cf304c03230cc8033e
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 1705441377
noncomputable def c1973tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x8520c401000000003100400004480c40110b71f7d2617042dc1df4985c10b70f7d26170010b0000040100469f4985110011a1d26144400468f49851100000521483000000000000c000000611203000001001d260b042dc48f4985c
noncomputable def c1973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x42dc1d2617460001148522c3800001d2611120001000002c38b7177df48c6110b1000001c08000461120b0e2dc5c77d23184b71700748c612dc5d23d23184b7173d260c510042d85217124b7171d260c512dc5df4983144b7173df48c61
noncomputable def c1973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1147989679137) c1973tll c1973tlr
noncomputable def c1973trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1c5cc7df48f627173077d23d89c5cc3df48f627173001d23d89c5cc3df7df4a71731f7df7d29c5cc48f48f627173123df7d29c5cc7d23df4a7173001df7d29c5cc1d23df4a10b71f4985d19c5cc0001df4a71730f48f7d29c5cc1df7df4a
noncomputable def c1973trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xb7177df7d2332dc5c77df48ccb7173df7d2332dc5c01df48ccb7173d23d2332dc5df48f48ccb71748f7d23300011261168bc010b0001d213000018521484c42dc498517860042cf49845c8010b7d261172000012611200cb7171d23d233
noncomputable def c1973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18413330794) c1973trl c1973trr
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73513686144838) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0x185217df7cf7df1df7d23df0077df4983d26074984985148527df48f7d21df4923d20074926117d23cf48f1d23d84480001c0000), (unpackWindows 5 3 6 0x42dc2dc5c010b000100000), c1973t⟩
theorem c1973tll_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tll.values = true := by
  decide +kernel
theorem c1973tlr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tlr.values = true := by
  decide +kernel
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1147989679137) c1973tll c1973tlr (by decide +kernel) c1973tll_closed c1973tlr_closed
theorem c1973trl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trl.values = true := by
  decide +kernel
theorem c1973trr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trr.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18413330794) c1973trl c1973trr (by decide +kernel) c1973trl_closed c1973trr_closed
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73513686144838) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 4265441377
noncomputable def c1974tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf40c804000760320122f1bdc293004580002010000000c80404b1f70a4c22f07dc293000053b01800000000060000051e8180000803c28b004b6f70a4c
noncomputable def c1974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94ec16380001e1479222c80000e08002000058e000947a16397899f7065125a7bdc194578980f065101170a7710496980f065125a67dc1945789ef70651
noncomputable def c1974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18726059041) c1974tll c1974tlr
noncomputable def c1974trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc4d9bdef7080026e14edab4d87def70b1361f7bdc2b4d9bdef70b1360007dc2b4d803ef7088bc6e149be22f078526f804b6e149beb4d8001f70b13600fbdc2
noncomputable def c1974trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25a7bdee0cd789ef7b8335e2603ee0cc9699f7b8335e267dee0cc000429d81300090a3ecbc000428f40322f078527d88bc6e149f60116001e04c96980fb833
noncomputable def c1974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18771691490) c1974trl c1974trr
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20164200894) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x214eef7b3ef603ef70a1e14a761bdc0fb800f0851f47a00038000), (unpackWindows 7 3 5 0x45e004b2f1325a6022c0020000), c1974t⟩
theorem c1974tll_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tll.values = true := by
  decide +kernel
theorem c1974tlr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tlr.values = true := by
  decide +kernel
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18726059041) c1974tll c1974tlr (by decide +kernel) c1974tll_closed c1974tlr_closed
theorem c1974trl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974trl.values = true := by
  decide +kernel
theorem c1974trr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974trr.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18771691490) c1974trl c1974trr (by decide +kernel) c1974trl_closed c1974trr_closed
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20164200894) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 5545441377
noncomputable def c1975tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x11203100400004520c4010042c00001004011a1d23a15800469f48e856000000000c40110b7077d2615001221df4982c00489f7d260b00000611483000000000000c000000611203000001001d260b042dc7df49854
noncomputable def c1975tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x461148b0e0000074984448000400000b0e0001123a189a442c4000007020001184482c38b71500748c612dc5477d23184488b7df49c391222c01d270e4488b1df49c390042d26117124b7157df48c61
noncomputable def c1975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1147989679137) c1975tll c1975tlr
noncomputable def c1975trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x11f498462800004984480300488748e2e1a22dc7df7df4a0042df49845c801227d238b8688b7077df7d2a22dc0077df4a7153077df7d2a22dc0001df4a10b71f4985519c54c0001df4a7153001df7d29c54c7df7df4a
noncomputable def c1975trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x488b1df7d2731222df7df49cc46967df48e6311a5801d2398c46961df48e631222c01df49ccb7157df7d233004687498591cb7150077d233000012611484c000449845a2f2dc5477df48cc011a7d261647
noncomputable def c1975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146756387347) c1975trl c1975trr
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73513149273414) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1f7df1df7c01df7d26074987df4877d26114801d249845f48e1d23984480001c0000), (unpackWindows 8 3 6 0x48842dc00468b7151222c010b000100000), c1975t⟩
theorem c1975tll_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tll.values = true := by
  decide +kernel
theorem c1975tlr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tlr.values = true := by
  decide +kernel
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1147989679137) c1975tll c1975tlr (by decide +kernel) c1975tll_closed c1975tlr_closed
theorem c1975trl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975trl.values = true := by
  decide +kernel
theorem c1975trr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975trr.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146756387347) c1975trl c1975trr (by decide +kernel) c1975trl_closed c1975trr_closed
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73513149273414) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 8105441377
noncomputable def c1976tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1140c804000470f20122fddecad5004580002010000000c8048bd1fb2b5422fc7ecad500005a38790000000006000005a28180000803cacb08bd77b2b54
noncomputable def c1976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25a2858e0000795a248045cad1f6122c80000e08002000058e5faa7ec99657aaf7b26595eaa03c99657ea80f26595eaa7ec99657eaf7b2659
noncomputable def c1976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18734718241) c1976tll c1976tlr
noncomputable def c1976trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d561fbdecad559def7b2b55600fdecaf55803f7b2b5561fbdeca22fdd95ab1b5560007eca22f4795ab188bf1e56ac622f5d95ab1bd560007eca
noncomputable def c1976trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17aaf7bd9335fabdef64cd7ea80fd9335eaa7ef64cd7ea9fbd9330116001e44c0024ad1c2f0117d95a3a8045f6568fa00012b4500d7aa80fd933
noncomputable def c1976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4215099088586) c1976trl c1976trr
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631473598) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x77bd3f7a03f6d1c76563caddec8fd900f295a368a00038000), (unpackWindows 7 3 5 0x45f88bd2fd55eaa022c0020000), c1976t⟩
theorem c1976tll_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tll.values = true := by
  decide +kernel
theorem c1976tlr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tlr.values = true := by
  decide +kernel
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18734718241) c1976tll c1976tlr (by decide +kernel) c1976tll_closed c1976tlr_closed
theorem c1976trl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trl.values = true := by
  decide +kernel
theorem c1976trr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trr.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4215099088586) c1976trl c1976trr (by decide +kernel) c1976trl_closed c1976trr_closed
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631473598) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 10665441377
noncomputable def c1977tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x313e6f70a4cc4f87dc293393e1f70a4c22f1bdc293000200f0a2c0000000060000051e8180000167a06008bc1f70a4c
noncomputable def c1977tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27c99f706515e2603c19467c980f06515e267dc1944045c28fc210116000080400000032010000f40c804045becfc21
noncomputable def c1977tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3933770025548) c1977tlll c1977tllr
noncomputable def c1977tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x259e858e22c80000e08002000058e000947a1639789becfe599f27bdc1945789c28fe599f270a3f9667c9becfe59
noncomputable def c1977tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8bc51f69be22f1b8526fb13e6e149bee4f9b8526fb13e1e149be000147d9e4800059f679222f078526fb93e1e149be
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31541138) c1977tlrl c1977tlrr
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617574692433) c1977tll c1977tlr
noncomputable def c1977trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31361f7bdc2e4d8001f70b13600fbdc2e4d803ef70b93e59f69bee4f947da6f88bc59f69bec4f967da6fb1360007dc2
noncomputable def c1977trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27c9d1f67f25e27b851fca7c9ee147f25e2747d9fc8045d1f67e2c4d9bdef70b9366f7bdc20117b851f88045d9f67e2
noncomputable def c1977trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3931538701762) c1977trll c1977trlr
noncomputable def c1977trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17899f7b8330008fb3ecbd78980fb8339f2603ee0cc04580078139f2767d9fc8000428f4030000fb3d00c002428fb2f
noncomputable def c1977trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe4f8fb3ed3c8bc3ecfb4fc4f8fb3ed3f13e428fb4f5e27bdee0ce7c9ef7b83322f10a3ed3f93e428fb4f
noncomputable def c1977trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2734182348851) c1977trrl c1977trrr
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617552173042) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3383983303102) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xdef67dec07dd9f6a3edb850f0a6f703ee003c1f67c28fb3d147a00038000), (unpackWindows 8 3 5 0xe4f989f08bc4f935e26022c0020000), c1977t⟩
theorem c1977tlll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlll.values = true := by
  decide +kernel
theorem c1977tllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tllr.values = true := by
  decide +kernel
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3933770025548) c1977tlll c1977tllr (by decide +kernel) c1977tlll_closed c1977tllr_closed
theorem c1977tlrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrl.values = true := by
  decide +kernel
theorem c1977tlrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrr.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31541138) c1977tlrl c1977tlrr (by decide +kernel) c1977tlrl_closed c1977tlrr_closed
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617574692433) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trll.values = true := by
  decide +kernel
theorem c1977trlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trlr.values = true := by
  decide +kernel
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3931538701762) c1977trll c1977trlr (by decide +kernel) c1977trll_closed c1977trlr_closed
theorem c1977trrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trrl.values = true := by
  decide +kernel
theorem c1977trrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trrr.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2734182348851) c1977trrl c1977trrr (by decide +kernel) c1977trrl_closed c1977trrr_closed
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617552173042) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3383983303102) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 11945441377
noncomputable def c1978tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010000f40c8048bc6f70a4c22f1ddc29300458000201000803c28b00023fb0a2c0000000060000051e81800000fb406008bc1f70a4c
noncomputable def c1978tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x251e858e0008fb41639789bfb065122c80000e08002000058e5e267dc1945789ef7065101170a3f084045d1f6c415e2603c1945789f770651
noncomputable def c1978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94384641) c1978tll c1978tlr
noncomputable def c1978trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31363fbbdc2c4d947f770b1361f7bdc2c4d9bdef70b136777bdc222f1d8526fb1360007dc20001d851e488bc1e149be22f1b8526fb13600fbdc2
noncomputable def c1978trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1789bfbb833011747f618d7899f7b8335e27bdee0cd789f77b833000147da04c002428fb2f0117b851f88000428f4030116001e04d78980fb833
noncomputable def c1978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600291475162) c1978trl c1978trr
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31541138) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xa3fafeefbbdef7b3ef603ee8fb7614dc287851fd87770dee07dc1f6800f0851f47a00038000), (unpackWindows 5 3 5 0x11785e26022c0020000), c1978t⟩
theorem c1978tll_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tll.values = true := by
  decide +kernel
theorem c1978tlr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tlr.values = true := by
  decide +kernel
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94384641) c1978tll c1978tlr (by decide +kernel) c1978tll_closed c1978tlr_closed
theorem c1978trl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978trl.values = true := by
  decide +kernel
theorem c1978trr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978trr.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600291475162) c1978trl c1978trr (by decide +kernel) c1978trl_closed c1978trr_closed
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31541138) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 14505441377
noncomputable def c1979tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x112031004010b49845c210042c0000100442dc7df4985c0001123d2621000000000c40110b7077d26170011b3d2614440046df498511000040074982c0000000000c000000611203000046c7498511042dc3df4985c
noncomputable def c1979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3d26111210b7074985d18000461120b0e10b1000001c08000400000b0e0000074984448b7171df48c612dc5cf7d23184b71700748c6100484f498314401217d260c512dc5d23d23184b7177df48c61
noncomputable def c1979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1241734581329) c1979tll c1979tlr
noncomputable def c1979trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1213077d23d88484c3df48f621213001d23d89c5cc3df7df4a71731f7df7d28484c48f48f627173123df7d29c5cc7d23df4a7173001df7d29c5cc1d23df4a10b71f4985d19c5cc0001df4a71730f48f7d29c5cc1df7df4a
noncomputable def c1979trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb7173df7d2332dc5df7df48ccb71748f7d23300485f48f48ccb7170077d2332dc5c77df48cc000449845b2f00484748f48cc00004984480300011261485b8010b7d2611720042c0007484c01213d23d233
noncomputable def c1979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79493367893858) c1979trl c1979trr
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73513686144838) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x7df7cf7df1df7d23df0077df4983d26074987df48f7d21df4923d20074926117d23cf48f1d23d84480001c0000), (unpackWindows 6 3 6 0x48442dc2dc5c010b000100000), c1979t⟩
theorem c1979tll_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tll.values = true := by
  decide +kernel
theorem c1979tlr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tlr.values = true := by
  decide +kernel
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1241734581329) c1979tll c1979tlr (by decide +kernel) c1979tll_closed c1979tlr_closed
theorem c1979trl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trl.values = true := by
  decide +kernel
theorem c1979trr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trr.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79493367893858) c1979trl c1979trr (by decide +kernel) c1979trl_closed c1979trr_closed
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73513686144838) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
