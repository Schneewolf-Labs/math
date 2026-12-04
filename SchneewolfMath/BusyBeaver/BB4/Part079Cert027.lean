import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c1913M : Machine 4 := unpackMachine4 15413559567
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228101d757d5f31735d5f57cc5cda0000a0407580b57cc00000000400000013589c000157d627173580b57cc
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ac4e09735beaf9d500000114e0973596af9d55cd6001675407580099d501d65abe754075beaf9d5
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602697) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38009ab69ae6fabeab8eb98005ab69ae60016ad8003beafaae000e5abeab8eb996afaae9ae65abeab8eb9beafaae
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf57d571e6b9d5f55bf000e04d571e6b980b55bf000e0009a5ceb980006a73ae602d56fceb9d5f55bf
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661134894743) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65737602) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55f5026a02d5f5796af001200140010000), (unpackWindows 6 3 5 0x26b99d735cd603ac0038000), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602697) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661134894743) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65737602) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 15413599567
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfe03c83f230ffc3df3f403100003fcf0c7ffd
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 15477447587
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8cfe0f0c03100000fc0ff3c31
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 15605447587
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100003c00ff3c31
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3c330fc3fe03c80fe33f8ffe
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 15797447587
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3ff80f233f83c3f3c7c31fcc43fc000030000c7ff1
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 15861447587
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3ff80f233f83c3f3c4331fcc403100003fcf0c7ff1
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 15925447587
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100000c00ff3c31
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0f0cfc330fcffe03c833e33f8cc3
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 15989447587
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0f0cc3f000ccfe3ff8303ffc7f31f3c403100003fcf0c40f2
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 16245447587
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f8ffe0fcfc3100003fc00c40f2
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 16437447587
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f33fbff103c8ffefcc7c310cc43fc00003c000c7cf1
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 16629447587
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccfe0fcfc3100003fc00c40f2
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 15416655267
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc30ff000f800f200fc830fe3c034f031003c400cc00003c000000c403cd
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 15416655487
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f233fbc3100000fc00c43cd
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 15416671207
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3400f23cf34f0cd00f340fcd03fc403f13cfc4f0310000000313c3c4fff1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc3ffe03ffbcffe0c0fc03fef0ffbc0fef00f800fe0c3f833fe
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 15480679207
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb3cd3f37fcdf0c4c0d0000031c0c43cd
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ffc3f03ffcfe33cbcf233fb003
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 16120679207
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcd30343cdcf37c3100340310000c00c0c700d
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03330ffc3f33fbcfec3c8cf2f3c8033
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 15416695207
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccfe0f340f23ffbf31f3c40310000300f0c7ff1
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 15800719207
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcffe03c8cfe0c0fcf1ffc7c310000031fcc43cd
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 16440719207
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3f33f83cd03c8ffef3c4331fcc403100000c0f0c7ff1
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 15416735267
noncomputable def c1932tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa81ebb4c3c720dbd8b0f1cbf6f62c3c73bdbd8b0f1cbdef62c00000000400f1c800f62c3c7207bd8b0f1cedef62c
noncomputable def c1932tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d73a9d00000008a040003d7328101e2000122407eef6bb4c002bb7aed3007e836bb4c01fafdaed3000a8009b7c
noncomputable def c1932tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2883500876) c1932tlll c1932tllr
noncomputable def c1932tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7881ebccd3c72fded6c4f1cef7b5b1000fb5cfb14f1cedfb5b13c72006d6c4f1c81fb5b13c72f7ed6c4f1c837b5b1
noncomputable def c1932tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4538201fa0dbd76407ebf6f5d901fbbdbd76400abdef5d901e3b7af33400a800f5d9002a07bd76400aedef5d9
noncomputable def c1932tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32411401421) c1932tlrl c1932tlrr
noncomputable def c1932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1309341) c1932tll c1932tlr
noncomputable def c1932trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfdb001b7ae056c0dbdeb815b3f6f7ae056dbdbdeb815b3def7ae056c0001e9815b000f7ae056c07bdeb815b6def7ae
noncomputable def c1932trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23963defdbe8e5800036fa396000fdbe8e5807bf6f8fdb3f7b7ae3f6cf7edeb8fdb6dfb7ae3f6c0dedeb8fdb6f7b7ae
noncomputable def c1932trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1089581594542) c1932trll c1932trlr
noncomputable def c1932trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23963f7bdbe8e58f7ef6fa3966dfbdbe8e580def6fa396001bdbe8e580dbf6fa3963f6fdbe8e59bdbf6fa39601fbdbe
noncomputable def c1932trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bd7389701e3bdae798003edeb9f6000e000a25c078836b9e6000e0027f1800001eb9d60000f7ae758078bf6b9e6
noncomputable def c1932trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2445563903422) c1932trrl c1932trrr
noncomputable def c1932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2445562281406) c1932trl c1932trr
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48649090) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xdef6fdec1bdedfb7bf607ec00dbd73dedefdbc1b7edef7bde07bc007ef6b7ed60daf6f5bdeb03d600240010000), (unpackWindows 6 3 5 0x7e9e39002a03c40038000), c1932t⟩
theorem c1932tlll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlll.values = true := by
  decide +kernel
theorem c1932tllr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tllr.values = true := by
  decide +kernel
theorem c1932tll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2883500876) c1932tlll c1932tllr (by decide +kernel) c1932tlll_closed c1932tllr_closed
theorem c1932tlrl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlrl.values = true := by
  decide +kernel
theorem c1932tlrr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlrr.values = true := by
  decide +kernel
theorem c1932tlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32411401421) c1932tlrl c1932tlrr (by decide +kernel) c1932tlrl_closed c1932tlrr_closed
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1309341) c1932tll c1932tlr (by decide +kernel) c1932tll_closed c1932tlr_closed
theorem c1932trll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trll.values = true := by
  decide +kernel
theorem c1932trlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trlr.values = true := by
  decide +kernel
theorem c1932trl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1089581594542) c1932trll c1932trlr (by decide +kernel) c1932trll_closed c1932trlr_closed
theorem c1932trrl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trrl.values = true := by
  decide +kernel
theorem c1932trrr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trrr.values = true := by
  decide +kernel
theorem c1932trr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2445563903422) c1932trrl c1932trrr (by decide +kernel) c1932trrl_closed c1932trrr_closed
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2445562281406) c1932trl c1932trr (by decide +kernel) c1932trl_closed c1932trr_closed
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48649090) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 15416735287
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x74e7c00004454000000b8591d0000000021404000084d5c5010074c00002c2474dd00584e3400064000b6a10e7d5000008080000000000800e7d10000020039f5400002081969300000501
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x196800004cbd374e00015f8700000584d5d980007000093170001e13574c5c0000357147020196800058538001900584d6974e7c0008555401d316135d5d0000000851c0800070002e14e
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514154830009669) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x16184d5c584d0002c0005000080000), (unpackWindows 8 3 6 0x74e7c74dd0196800190074d374e0001c0000), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514154830009669) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 15416735487
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfefff40f2f3fbc310ff7cfc0000cfc00c4ffd
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 15416751207
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c8cfef0c400000c43fd
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 15480759207
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3df3f43fd30c7c31000300000c43f1
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff3fbc030fc80fe33f8c3f
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 16120759207
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffcfe03c8cfef0ccffdf0f43fdf0c4000f00003130f7ffd
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 15416775207
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33f83fd03c8ffef3c4331fcc403100003c0f0c7ff1
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 15800799207
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3ff80f233f83c3ffc7f31f3c40310000300f0c43fd
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 16440799207
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f33f83fd03c8ffef3c4331fcc403100003c0f0c7ff1
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 15419871207
noncomputable def c1941tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114e080002731382bbee5cc659407bc731965bbef1cc6596efb800596501ee0026594000000228100000000402efb800028101da000122407b9731965
noncomputable def c1941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf7900b9ac67de402e6b1aefb80b98be01ef98e62faefbe6398be3de400016980038009cb67de40001658000013989e000198e627807b80b98be
noncomputable def c1941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74650498) c1941tll c1941tlr
noncomputable def c1941trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3dde5cc7379f779731cde3dde0017379f778005cde000e5cc737aefb97357ca01ef1cd5f2aefb800b7ca7de598e6b1807b800b7ca01ee5cd5f2aefbc7357ca
noncomputable def c1941trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf77e639bd77ddf98e6f5c003e639bc73dde02e6f5df7780b9bd73dde0002ebdf778000baf3ddf1cc7379f77c731cde000e0009a5c0038139bc7
noncomputable def c1941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014176990) c1941trl c1941trr
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063380032198) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6639027202e63989731001200140010000), (unpackWindows 6 3 5 0x2efb80f77dde7bbc0038000), c1941t⟩
theorem c1941tll_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tll.values = true := by
  decide +kernel
theorem c1941tlr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tlr.values = true := by
  decide +kernel
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74650498) c1941tll c1941tlr (by decide +kernel) c1941tll_closed c1941tlr_closed
theorem c1941trl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trl.values = true := by
  decide +kernel
theorem c1941trr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trr.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014176990) c1941trl c1941trr (by decide +kernel) c1941trl_closed c1941trr_closed
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063380032198) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 15483879207
noncomputable def c1942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d3334c310000031c0c7c31
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf2ff340f2c3cbcf2
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1942tll c1942tlr
noncomputable def c1942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff30ffc3fc3ffcff
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tll.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tlr.values = true := by
  decide +kernel
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942trl.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942trr.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 16123879207
noncomputable def c1943tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03400dc034c0dc0c4c310000c0000c7c31
noncomputable def c1943tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233cbcf20fc80f2f334fcdff370f2
noncomputable def c1943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1943tll c1943tlr
noncomputable def c1943trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfeffc80fec3f83fe
noncomputable def c1943trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3ff3ff3fff0ffc0fcc3ff0fccff
noncomputable def c1943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1943trl c1943trr
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1943t⟩
theorem c1943tll_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tll.values = true := by
  decide +kernel
theorem c1943tlr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tlr.values = true := by
  decide +kernel
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1943tll c1943tlr (by decide +kernel) c1943tll_closed c1943tlr_closed
theorem c1943trl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943trl.values = true := by
  decide +kernel
theorem c1943trr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943trr.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1943trl c1943trr (by decide +kernel) c1943trl_closed c1943trr_closed
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 15419895267
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f203fc800f23c337f0cd303cbf30c000c7330c00000330c3cc30f031
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcfff303ff0ff8303f0cfff30fe00ffbfff2cffc8fff20c3f8c3fe
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 15419895367
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0df337cf1ffc7c0d00c7c310000c0c3c33f31
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff33f83fe03c83f200f8ffe
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 15419895387
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0dfcc7cf1ffc4c31f0c4f0c0000c0c00c4f31
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff00fcc3f3cfccfe0ff83f2ff340f203f8ffe
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 15419895467
noncomputable def c1947tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da000122407ac57192dbbda0000a04f77e632bd47ddf98caf5000000022817ddeb8caf50003ae32bd43ddeb8caf51f7780b2bd400000000400f7780b2bd4000e04caf50003e632bd4
noncomputable def c1947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe00272d807bae2b8be3dde00172d8000662b89e000004e6279f778005cb600009cc4e080000045382000115c4e0aefa800596501ea5cc64b6efa973192d01ea00265940002e2b89e
noncomputable def c1947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228411828525) c1947tll c1947tlr
noncomputable def c1947trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ddf15c577800397315de000f15c577807b97317cabbee5cc5f28f77c5715de01ef15c5f2aefb80057ca01ee0025f2807b80b98be01ef98ae2faefbe62b8bebbee02e62faefbc5717ca
noncomputable def c1947trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f7780b9ac7000e04e6b1df77e62bac7000f98aeb1cf77e62bac73dde02e6b1c003ae2bac73ddeb8aeb1c00380026977dde5cc5779f7780006973dde0001a9df77ae2bac7
noncomputable def c1947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062894507486) c1947trl c1947trr
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228655859902) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9c80b92e6315c7315ae2b001200140010000), (unpackWindows 6 3 5 0x2efb80f77dde7bbc0038000), c1947t⟩
theorem c1947tll_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tll.values = true := by
  decide +kernel
theorem c1947tlr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tlr.values = true := by
  decide +kernel
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228411828525) c1947tll c1947tlr (by decide +kernel) c1947tll_closed c1947tlr_closed
theorem c1947trl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trl.values = true := by
  decide +kernel
theorem c1947trr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trr.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062894507486) c1947trl c1947trr (by decide +kernel) c1947trl_closed c1947trr_closed
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228655859902) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 15419951207
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe3c3f800f203fcbf03e3c3f4f3fd0000000313c0c4fffd
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffcfffeffff8303ffcff80ffe00ff833fe3cff83ffe
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 15419959207
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79b6ad8d501e6002635407996ad8d59c665ab6354075800048900000000402715800028100000008a0671980058d5
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe0026ab8f388005aae8ce20016ab8000013579e00000114e0800026af3820000dabce0800055b579e
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686962030805) c1949tll c1949tlr
noncomputable def c1949trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2338b6adace8ce25ab6b38003b6adace3ce2dab6b3800396adace9c6602d5b18079d5b56c69c6756d5b18f3896adace
noncomputable def c1949trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf56d66fe338d5b59b7000e04d66fe33880b59b7000e000965cf3880005a73ce202d66dcf38d5b59b7
noncomputable def c1949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348290455) c1949trl c1949trr
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615651014) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55b5026a02d5b5696ad001200140010000), (unpackWindows 6 3 5 0x271980f38ce279c40038000), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686962030805) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949trl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trl.values = true := by
  decide +kernel
theorem c1949trr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trr.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348290455) c1949trl c1949trr (by decide +kernel) c1949trl_closed c1949trr_closed
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615651014) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 15419975367
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3df3f7cf1ffc7c3d00c7c310000ccc3f33f31
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff33f83fe03c83f20cf8ffe
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 15419975387
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c4ff1f0f40310000ccc3f33c31
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fc3fe03c83f233f8c3f
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 15423055227
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23337ccd03cb031000300c00c7c31
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3ff3c8cfef3fbc3f
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 15423055247
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23337ccd03cb031000300c00c7c31
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3ff3c8cfef3fbc3f
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 15423055327
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f0ffcccd03c8cfe00c7c310000c00c03000d
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 15423055427
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd03c800dc034ccd00c70310000c00c0f3c31
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3f8c3f33cbcf233fbc3f
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 15423055527
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4331c3f33fc00c4fc0c0f0cc000000c00f0333c
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f0ffccfe3ff8c3f3334fcdf3c7ff10c340f2
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 15423055567
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f33fbcfef0fccf2f3340f2f0c4000c0f00313337cf2
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 15423063207
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23337ccd03cbc310000031c0c700d
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3ff3c8cfef3fbc3f
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 15423095227
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c4331fcc430c00000c00f00031
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfccfe3334fcd03c8ffe
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 15423095247
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdc3c7c3103c7c0d00c4f0cfc33c0c0000c0c0c33031
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3fbff233f83f233cbcf23fc8c3f
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 15423095267
noncomputable def c1961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe30ffc31000030c00c4ccd
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  decide +kernel
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 15423095327
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fcf3f33f8fcd03c8ffeffc7f31f3c4031000030cf0c4ccd
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 15423095347
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fcf3f33f8fcd03c8ffeffc7f31f3c4031000030cf0c4ccd
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 15423095427
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1f0c7f31f3c433c0000cc03f00031
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfccfe3334fcd03c8ffe
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 15423095467
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c4ccdf337f3c000033c3cf0031
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3ff3c8cfef3fbc3f
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 15423095527
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100000c00cf3c31
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfccfe3334fcd03c8ffe
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 15423095547
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0dfc37cf1fcc40f1ffc4f3c00c4c3c00003000cf3c31
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcf3f3ff8c3f33fc0f20fc8fcd3337ccdff34cfe
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 15423095567
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fcf3f33f8fcd03c8ffeffc7f31f3c4031000033cf0c4ccd
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 15423103207
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fcf3f33f8fcd03c8ffe0c37cf1ffc7c310000031fcc4ccd
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 15807111207
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337cf1ffc7c31000030000c7f31
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfcffe03c833e33f80c3
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 16447111207
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfcc7cf1ffc7c3100003c000c4331
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfcffe03c833e33f80f3
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 15807119207
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337cf13fc7ff1f0c7f31000030000c4cf1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fc33f3cfcffe03c8cfe0ff83c3
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 16447119207
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff1f0c433100003c000c7f31
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f0cfcf3f0ff8ffe3f340f233f83f3
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 15423135227
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc00f20c3f8303f000c4f03100003c0003c03030fd
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 15423135247
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cfdf3f70310003c0c00c7c31
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3ff3c8cfef3fbc3f
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 15423135327
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f0ffccfd03c8cfef030031000000c3033c31
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 15423135347
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f0ffccfd03c8cfe00c7c310003c00f030c3d
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 15423135367
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe03c8c3e30ffc3130f7c0c0003c0000c4cfd
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 15423135387
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe30ffc310003c0c00c4cfd
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 15423135427
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfe03c8cfe30fccfd30f7c3d00c4000f003c3cf0c7cfd
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 15423135447
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3f33fbcfe0ffccfdf3f40310003c3cf0c40f2
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 15423135527
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31f0c43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f0ffccfe3ff8c3f33f4ffdfcc7cf1ffc40f2
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 15423135547
noncomputable def c1983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe30ffc310003c3c00c4cfd
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1983t⟩
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  decide +kernel
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 15423135567
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe30ffc310003c3c00c4cfd
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 15423135587
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40310003c00f0f3c31
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe30ffcff
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 15423143207
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3f33fbcfe0ffccfdf3f7c310000031f0f40f2
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 15487151207
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf23c0fbf0fd0c3f4f0fdfc0cbf0313c0f4003100003c0003c0c7f03d
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3fc03ff0cffc303f0c3fff0fe0c3f8f0fefc00cf0ff
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 16127151207
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cfdf3f7c32f0c4c3d0003c0000c7c3d
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffcc3f33fbcfef0cccff
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 15423159207
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff3f8c3f0fffcfd03cbc31000003133f4cfe
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 15423175227
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f0ffccfd03c8cfe0f30031000000c0333c31
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 15423175247
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100003c00f33c31
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff8c3f3cfc0f233f43fd3ff4cfe
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 15423175327
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f3cfccfe3ff40f23ffbff1fcc7cf100c40000c003ccf0c4cfd
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 15423175347
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f3cfccfe3ff40f23ffbff1fcc7cf1f0c40000f300310cc4cfd
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 15423175427
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfe30fc3fff3f40f230f7c3d33f4cfe
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 15423175447
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe30ffc3100003fc00c4cfd
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 15423175467
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe30ffc3100003fc00c4cfd
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 15423175487
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4031f0c7c3d0ff0ffc0000cfcf3f3ffc
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f03c8cfef3f8cff
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 15423175527
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100003c00ff3c31
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfccfe33f4ffd03c8ffe
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 15423175547
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7f3d0fc7f31f3c7ff1f0c4ffc00c4cfc00003c00ff0331
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcf3f3ff8c3f33fc0f20fc8ffdf3f43fdfff4cfe
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 15423183207
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f43f10000031f0c7c3d
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffccfefff40f20fc8c3f
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 15807191207
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cf1ffc7c31000030000c7f31
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfcffe03c8cfe0ff83c3
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 16447191207
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfcc7cf1ffc7c3100003c000c4331
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfcffe03c8cfe0ff83f3
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 15423199207
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe30fccfd0000031f0c40f2
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 16712783207
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c7031000300000c4c31
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f403d0fc4ff1ffc703d
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333bc0e033bcf2f0c80f233c83f2
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3f33ffc030f38fceff38c3f
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 16725447227
noncomputable def c2005tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33030cc033303c0c0c0300c0c003303c30000c030300c30000000c0003c000f300000c0
noncomputable def c2005tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0cc7fc3100cc7cc31fc0c40c313f0c7c031fcc3000310cc33cc0c00c33c30c3cc30f031
noncomputable def c2005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c2005tll c2005tlr
noncomputable def c2005trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33bfcf20c3380cf23c3cbf0f23f3cbf332ff0c8f332fc0c8f331fccc4f0323f0c800f2
noncomputable def c2005trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33fff0fc333ffc0fffcc30c0fc3c3ffcc0ff003ff00cfcce033383cceff33bf0c3
noncomputable def c2005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2005trl c2005trr
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0x3f3c3f00), c2005t⟩
theorem c2005tll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tll.values = true := by
  decide +kernel
theorem c2005tlr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlr.values = true := by
  decide +kernel
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c2005tll c2005tlr (by decide +kernel) c2005tll_closed c2005tlr_closed
theorem c2005trl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trl.values = true := by
  decide +kernel
theorem c2005trr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trr.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2005trl c2005trr (by decide +kernel) c2005trl_closed c2005trr_closed
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 16725447247
noncomputable def c2006tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c00c30330c3cc30f00c00003c0000c033f00c
noncomputable def c2006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032303c7c0f13c0cbf031300c7c0313c0c400f1
noncomputable def c2006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2006tll c2006tlr
noncomputable def c2006trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e3cfcbf3f23c03803f20c3c8f0f2fc3c833f2
noncomputable def c2006trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0fc30ff3c3fc303f3c33bf0cefc00cf03f
noncomputable def c2006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2006trl c2006trr
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2006t⟩
theorem c2006tll_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tll.values = true := by
  decide +kernel
theorem c2006tlr_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tlr.values = true := by
  decide +kernel
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2006tll c2006tlr (by decide +kernel) c2006tll_closed c2006tlr_closed
theorem c2006trl_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006trl.values = true := by
  decide +kernel
theorem c2006trr_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006trr.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2006trl c2006trr (by decide +kernel) c2006trl_closed c2006trr_closed
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 16725447267
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300313c0c7f30cccc30f30c000c4c30cf0c30030c00003c000c0c30330c
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff303f3c33bf0cefc00fc0f20c33b00f23c0c800f2303cb30ce
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 16725447287
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c700313c0c7f30cccc30f30c000c7c30cc0c30c30cc00300000f0000000c00c30330c
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ffc0c30c0ff00c3fc00c00c33030ff0cecc338f0cef03c800f2c03c8c0f20c3380003
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 16725447327
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x62422813c56000ae862b70af46608adccbd1980000000228100017a624700038af4c44000000004022b4000010000014c48400003b2f4c44
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c577a61d2cf158000403000e000a25c003e24289701e34c496280788057a2e00000114e08000484538201e20001628078d197a2e
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036662655929) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f4c519700aecbd057a5312bd1989080010000), (unpackWindows 4 3 5 0x1e278ac0038000), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036662655929) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 16725447367
noncomputable def c2010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c003300c303330000030000c030c0
noncomputable def c2010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0c4f31fcc4031cc30f0cfc30c31
noncomputable def c2010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2010tll c2010tlr
noncomputable def c2010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce303bc0e033bcf2f0cbf3203c800e
noncomputable def c2010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfff03300fc033c0fcc3
noncomputable def c2010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2010trl c2010trr
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2010t⟩
theorem c2010tll_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tll.values = true := by
  decide +kernel
theorem c2010tlr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tlr.values = true := by
  decide +kernel
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2010tll c2010tlr (by decide +kernel) c2010tll_closed c2010tlr_closed
theorem c2010trl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trl.values = true := by
  decide +kernel
theorem c2010trr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trr.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2010trl c2010trr (by decide +kernel) c2010trl_closed c2010trr_closed
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 16725447387
noncomputable def c2011tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3300c0c3330000030000c030c0
noncomputable def c2011tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbf3130cbc31fc3003130c4f31
noncomputable def c2011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2011tll c2011tlr
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfc03ffc0fcc330fcc03f338003033bf3203cbcf2333bc03
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011tll_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tll.values = true := by
  decide +kernel
theorem c2011tlr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tlr.values = true := by
  decide +kernel
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2011tll c2011tlr (by decide +kernel) c2011tll_closed c2011tlr_closed
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 16725447467
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032fc0c800313c0c7f0310ccf0f33c00003c00000cf3f33c
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fff0030c0fcf03f0c338f0ce0c3c8f0f2fc3cbf0ce
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 16725447527
noncomputable def c2013tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c56c6332f0078b1999ac01e336666b0078d1999ac00014ccc400000667999c000000004022b4000010000013ccc4000005e9999c
noncomputable def c2013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13114e0800066622813c56000ae840000045382000ecccf3100038af4cc43c5746332f0f15e66ccbc3c577a332f00000002281
noncomputable def c2013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036644830396) c2013tll c2013tlr
noncomputable def c2013trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8adecccd99a2b7d18c6668adf99b199a2b7de8c66601e2015e8ba2b7b18c66601e2cccd628078cf3358a01e34ccd62a2b7cd8c666
noncomputable def c2013trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c577a65f3cf15cd997cf3c574665f3cf15e6797cf000e000a25c003e6628978adf4ccd99a2b78af46663c56000100cf15b1997cf
noncomputable def c2013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385803163238) c2013trl c2013trr
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473866) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2f4ce679a33336658cc805715e94cce799b333bd1999b28c64d8c631999880010000), (unpackWindows 4 3 5 0x1e278ac0038000), c2013t⟩
theorem c2013tll_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tll.values = true := by
  decide +kernel
theorem c2013tlr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tlr.values = true := by
  decide +kernel
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036644830396) c2013tll c2013tlr (by decide +kernel) c2013tll_closed c2013tlr_closed
theorem c2013trl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013trl.values = true := by
  decide +kernel
theorem c2013trr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013trr.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385803163238) c2013trl c2013trr (by decide +kernel) c2013trl_closed c2013trr_closed
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473866) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 16725447567
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4f3100c4f3cfcf0c310cf30c0c0f03000003000cc0333c
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fff03f30fc3ff3380ce3338cf2fcc80f2f3cbc03
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 16725447587
noncomputable def c2015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf303c30f3c3ccc030c000030000c0003c
noncomputable def c2015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323cc7f31f0c8c313cf3f3c00c7c31
noncomputable def c2015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2015tll c2015tlr
noncomputable def c2015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cccef33bc033c3bf0ef3c8c0ef0380ce
noncomputable def c2015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33ffc3f330fcc330fcf3f
noncomputable def c2015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2015trl c2015trr
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2015t⟩
theorem c2015tll_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tll.values = true := by
  decide +kernel
theorem c2015tlr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tlr.values = true := by
  decide +kernel
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2015tll c2015tlr (by decide +kernel) c2015tll_closed c2015tlr_closed
theorem c2015trl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015trl.values = true := by
  decide +kernel
theorem c2015trr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015trr.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2015trl c2015trr (by decide +kernel) c2015trl_closed c2015trr_closed
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 16728655207
noncomputable def c2016tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103300ccc0f3300c0c000003c00000303c0c0
noncomputable def c2016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30d00c34330d3cc34f331fc0c403310ccc7f331
noncomputable def c2016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2016tll c2016tlr
noncomputable def c2016trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ce3f3cbfcf20c33bf0f2fc0c800f23c3c80cf2
noncomputable def c2016trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0c0fff03f0ccfffcce033383cce3f33bf003
noncomputable def c2016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2016trl c2016trr
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2016t⟩
theorem c2016tll_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tll.values = true := by
  decide +kernel
theorem c2016tlr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tlr.values = true := by
  decide +kernel
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2016tll c2016tlr (by decide +kernel) c2016tll_closed c2016tlr_closed
theorem c2016trl_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016trl.values = true := by
  decide +kernel
theorem c2016trr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016trr.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2016trl c2016trr (by decide +kernel) c2016trl_closed c2016trr_closed
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 16728663207
noncomputable def c2017tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f13c0c7f031003c4c03100003c000000c7c031
noncomputable def c2017tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323cc37f30d3c0c8030d0c034f00dfc034330d
noncomputable def c2017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c2017tll c2017tlr
noncomputable def c2017trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e3cfcbf3f23c03803f20c3c8f0f2fc3c833f2
noncomputable def c2017trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0fc30ff3c3fc303f3c33bf0cefc00cf03f
noncomputable def c2017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2017trl c2017trr
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2017t⟩
theorem c2017tll_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tll.values = true := by
  decide +kernel
theorem c2017tlr_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tlr.values = true := by
  decide +kernel
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c2017tll c2017tlr (by decide +kernel) c2017tll_closed c2017tlr_closed
theorem c2017trl_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017trl.values = true := by
  decide +kernel
theorem c2017trr_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017trr.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2017trl c2017trr (by decide +kernel) c2017trl_closed c2017trr_closed
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 16728671207
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330d3cc37c30dc0c34c30d0cc34f031fc0c4003100003c000c00c4030d
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff303f3c33bf0cefc00fc0f20c33b00f23c0c800f2303cb30ce
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 16728703207
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3db34d353b5e2cdb304000669a91d3b56000b2840038b34d356be19b66d40000000228100000000401ab400001006be00166d400005352281
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed78b3486b3b5f6cd21aced58000403000e0009a5c003d35269701da01668b8076e6d9a3e00000114e080006a4538201da0001628076e69a7ca
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020016159937) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x334d66d900b36cd859b5b3416694d480010000), (unpackWindows 5 3 5 0x1daf01da76ac0038000), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020016159937) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
